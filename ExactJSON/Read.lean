module

public import ExactJSON.Render
public import ExactJSON.Utf8
public import ExactJSON.Scanner

@[expose] public section

namespace ExactJSON

def firstDifference {α : Type} [DecidableEq α] : List α → List α → Nat → Nat
  | a :: as, b :: bs, i => if a = b then firstDifference as bs (i + 1) else i
  | _, _, i => i

structure ReaderState where
  spelling : Spelling
  offset : Nat
  utf8 : Utf8.State
  scan : Scan.State
  bytes : ByteArray

abbrev Reader : Type := ReaderState

def Reader.start (sp : Spelling) (maxDepth : Nat) : Reader := ⟨sp, 0, .idle, Scan.start maxDepth, .empty⟩

def Reader.step (r : Reader) (x : UInt8) : Except ReadError Reader :=
  match Utf8.step r.utf8 x with
  | none => .error ⟨r.offset, "not UTF-8"⟩
  | some (u, none) =>
    if (Scan.step r.scan '\u0080').isSome then .ok ⟨r.spelling, r.offset + 1, u, r.scan, r.bytes.push x⟩
    else .error ⟨r.offset, "no JSON text goes on with this character"⟩
  | some (u, some c) =>
    match Scan.step r.scan c with
    | some s => .ok ⟨r.spelling, r.offset + 1, u, s, r.bytes.push x⟩
    | none => .error ⟨r.offset, "no JSON text goes on with this character"⟩

def Reader.finish (r : Reader) : Except ReadError Value :=
  match r.utf8, Scan.finish r.scan with
  | .idle, some v =>
    match r.spelling with
    | .any => .ok v
    | .canonical =>
      let canonical := v.render.toUTF8
      if canonical = r.bytes then .ok v
      else .error ⟨firstDifference r.bytes.data.toList canonical.data.toList 0, "not the canonical text"⟩
  | _, _ => .error ⟨r.offset, "the text ends early"⟩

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
