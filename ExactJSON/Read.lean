module

public import ExactJSON.Render
public import ExactJSON.Utf8
public import ExactJSON.Scanner
public import ExactJSON.CanonScanner

@[expose] public section

namespace ExactJSON

inductive Scanning where
  | any (s : Scan.State)
  | canonical (s : CScan.State)

def Scanning.start : Spelling → Nat → Scanning
  | .any, d => .any (Scan.start d)
  | .canonical, d => .canonical (CScan.start d)

def Scanning.step : Scanning → Char → Option Scanning
  | .any s, c => (Scan.step s c).map .any
  | .canonical s, c => (CScan.step s c).map .canonical

def Scanning.stepRange : Scanning → Nat → Nat → Bool
  | .any s, _, _ => (Scan.step s '\u00a0').isSome
  | .canonical s, lo, hi => CScan.stepRange s lo hi

def Scanning.allows (s : Scanning) : Utf8.State → Bool
  | .idle => true
  | .pending _ lo hi _ => s.stepRange lo hi

def Scanning.finish : Scanning → Option Value
  | .any s => Scan.finish s
  | .canonical s => CScan.finish s

structure ReaderState where
  offset : Nat
  utf8 : Utf8.State
  scan : Scanning

abbrev Reader : Type := ReaderState

def Reader.start (sp : Spelling) (maxDepth : Nat) : Reader := ⟨0, .idle, Scanning.start sp maxDepth⟩

def Reader.step (r : Reader) (x : UInt8) : Except ReadError Reader :=
  match Utf8.step r.utf8 x with
  | none => .error ⟨r.offset, "not UTF-8"⟩
  | some (u, none) =>
    if r.scan.allows u then .ok ⟨r.offset + 1, u, r.scan⟩
    else .error ⟨r.offset, "no text of this spelling goes on with this character"⟩
  | some (u, some c) =>
    match r.scan.step c with
    | some s => .ok ⟨r.offset + 1, u, s⟩
    | none => .error ⟨r.offset, "no text of this spelling goes on with this character"⟩

def Reader.finish (r : Reader) : Except ReadError Value :=
  match r.utf8, r.scan.finish with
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
