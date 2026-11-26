module

public import ExactJSON.Utf8
public import ExactJSON.Scanner

@[expose] public section

namespace ExactJSON

@[inline] def Scan.State.allows (s : Scan.State) : Utf8.State → Bool
  | .idle => true
  | .pending _ lo hi _ => Scan.stepRange s lo hi

structure ReaderState where
  offset : Nat
  utf8 : Utf8.State
  scan : Scan.State

abbrev Reader : Type := ReaderState

def Reader.start (sp : Spelling) (maxDepth : Nat) : Reader := ⟨0, .idle, Scan.start sp maxDepth⟩

@[inline] def Reader.step (r : Reader) (x : UInt8) : Except ReadError Reader :=
  match Utf8.step r.utf8 x with
  | none => .error ⟨r.offset, "not UTF-8"⟩
  | some (u, none) =>
    if r.scan.allows u then .ok ⟨r.offset + 1, u, r.scan⟩
    else .error ⟨r.offset, "no text of this spelling goes on with this character"⟩
  | some (u, some c) =>
    match Scan.step r.scan c with
    | some s => .ok ⟨r.offset + 1, u, s⟩
    | none => .error ⟨r.offset, "no text of this spelling goes on with this character"⟩

def Reader.finish (r : Reader) : Except ReadError Value :=
  match r.utf8, Scan.finish r.scan with
  | .idle, some v => .ok v
  | _, _ => .error ⟨r.offset, "the text ends early"⟩

@[export exactjson_value_read]
def Value.read (sp : Spelling) (maxDepth : Nat) (b : ByteArray) : Except ReadError Value :=
  b.foldlM Reader.step (Reader.start sp maxDepth) >>= Reader.finish

def ReadError.text (e : ReadError) : String := s!"at byte {e.offset}: {e.message}"

def lineStep (st : Array ByteArray × ByteArray) (x : UInt8) : Array ByteArray × ByteArray :=
  if x = 10 then (st.1.push st.2, .empty) else (st.1, st.2.push x)

def splitLines (b : ByteArray) : Option (Array ByteArray) :=
  let st := b.foldl lineStep (#[], .empty)
  if st.2.size = 0 then some st.1 else none

def readNumbered {α : Type} (read : ByteArray → Except ReadError α) : Nat → List ByteArray → Except String (List α)
  | _, [] => .ok []
  | n, l :: ls =>
    match read l with
    | .ok v => (v :: ·) <$> readNumbered read (n + 1) ls
    | .error e => .error s!"line {n}: {e.text}"

def Value.readLines (sp : Spelling) (maxDepth : Nat) (b : ByteArray) : Except String (Array Value) :=
  match splitLines b with
  | none => .error "the last line has no line feed at its end"
  | some lines => List.toArray <$> readNumbered (Value.read sp maxDepth) 1 lines.toList

end ExactJSON
