module

public import ExactJSON.Rfc8259

@[expose] public section

namespace ExactJSON

namespace Decimal

/-- The text of a decimal: the digits of its mantissa, each once and none added, with a point among them or at
their edge when its exponent puts one there, and the `0` that JSON then needs on a side with no digit (`0.5`,
`1.0`, `37.7749`); otherwise the digits, `e` and the exponent (`1e1`, `5e-2`, `625e-4`). -/
def text (d : Decimal) : String :=
  let ds := Nat.toDigits 10 d.digits
  let point : Int := ds.length + d.exponent
  let orZero (cs : List Char) : List Char := if cs = [] then ['0'] else cs
  String.ofList <| (if d.negative then ['-'] else []) ++
    if 0 ≤ point ∧ d.exponent ≤ 0 then orZero (ds.take point.toNat) ++ '.' :: orZero (ds.drop point.toNat)
    else ds ++ 'e' :: (toString d.exponent).toList

end Decimal

def finiteFloat (x : Float) : Bool :=
  (x.toBits.toNat / 2 ^ 52) % 2 ^ 11 != 2 ^ 11 - 1

def floatOf? (m : Int) (q : Int) : Option Float :=
  let magnitude : Option Float :=
    if m = 0 then some 0.0
    else
      let n : Int := (Nat.toDigits 10 m.natAbs).length
      if n + q > 309 then none
      else if n + q < -324 then some 0.0
      else some (Float.ofScientific m.natAbs (q < 0) q.natAbs)
  match magnitude.map fun f => if m < 0 then -f else f with
  | some x => if finiteFloat x then some x else none
  | none => none

def floatValue (x : Float) : Rat :=
  let bits := x.toBits.toNat
  let magnitude : Rat :=
    if bits / 2 ^ 52 % 2 ^ 11 = 0 then ((bits % 2 ^ 52 : Nat) : Rat) * (2 : Rat) ^ (-1074 : Int)
    else ((bits % 2 ^ 52 + 2 ^ 52 : Nat) : Rat) * (2 : Rat) ^ (((bits / 2 ^ 52 % 2 ^ 11 : Nat) : Int) - 1075)
  if bits ≥ 2 ^ 63 then -magnitude else magnitude

namespace Decimal

def value (d : Decimal) : Rat := (d.mantissa : Rat) * (10 : Rat) ^ d.exponent

def digitCount (d : Decimal) : Nat := (Nat.toDigits 10 d.digits).length

def ReadsBack (d : Decimal) (x : Float) : Prop := floatOf? d.mantissa d.exponent = some x

def IsShortest (d : Decimal) (x : Float) : Prop :=
  d.ReadsBack x ∧
    ∀ d' : Decimal, d'.ReadsBack x →
      d.digitCount < d'.digitCount ∨
        (d.digitCount = d'.digitCount ∧
          ((d.value - floatValue x).abs < (d'.value - floatValue x).abs ∨
            ((d.value - floatValue x).abs = (d'.value - floatValue x).abs ∧ (d' = d ∨ d.digits % 2 = 0))))

end Decimal

/-- A float that a JSON number holds: finite, and not -0.0, as a decimal zero has no sign. -/
structure FiniteFloat where
  val : Float
  finite : val.isFinite = true
  notNegZero : val.toBits ≠ 0x8000000000000000

/-- The float, unless it is NaN, infinite or -0.0. A caller that wants +0.0 for -0.0 asks for `ofFloat? (x + 0.0)`. -/
def FiniteFloat.ofFloat? (x : Float) : Option FiniteFloat :=
  if h : x.isFinite = true ∧ x.toBits ≠ 0x8000000000000000 then some ⟨x, h.1, h.2⟩ else none

def hexChar (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def mustEscape (c : Char) : Bool :=
  c.toNat < 0x20 || (0x7F ≤ c.toNat && c.toNat ≤ 0x9F) || c.toNat == 0x2028 || c.toNat == 0x2029

def escapeChar (c : Char) : String :=
  if c = '"' then "\\\""
  else if c = '\\' then "\\\\"
  else if c = '\x08' then "\\b"
  else if c = '\t' then "\\t"
  else if c = '\n' then "\\n"
  else if c = '\x0c' then "\\f"
  else if c = '\r' then "\\r"
  else if mustEscape c then
    "\\u" ++ (hexChar (c.toNat / 4096 % 16)).toString ++ (hexChar (c.toNat / 256 % 16)).toString ++
      (hexChar (c.toNat / 16 % 16)).toString ++ (hexChar (c.toNat % 16)).toString
  else c.toString

def stringText (s : String) : String := "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

mutual

def write : Value → String
  | .null => "null"
  | .boolean b => if b then "true" else "false"
  | .integer n => toString n
  | .decimal d => d.text
  | .string s => stringText s
  | .array ⟨items⟩ => "[" ++ writeItems items ++ "]"
  | .table members => "{" ++ writeMembers members ++ "}"

def writeItems : List Value → String
  | [] => ""
  | [v] => write v
  | v :: vs => write v ++ "," ++ writeItems vs

def writeMembers {lo : Option String} : Members lo → String
  | .nil => ""
  | .cons k _ v .nil => stringText k ++ ":" ++ write v
  | .cons k _ v rest => stringText k ++ ":" ++ write v ++ "," ++ writeMembers rest

end

def Holds (b : ByteArray) (v : Value) : Prop := ∃ s, String.fromUTF8? b = some s ∧ Rfc8259.Text s.toList v

def Begins (maxDepth : Nat) (p : ByteArray) : Prop := ∃ rest v, Holds (p ++ rest) v ∧ v.depth ≤ maxDepth

structure ReadError where
  offset : Nat
  message : String
  deriving DecidableEq, Repr

/-- The text of an error: the offset of the byte where reading stopped, and why. -/
def ReadError.text (e : ReadError) : String := s!"at byte {e.offset}: {e.message}"

inductive DecodeError where
  | read (error : ReadError)
  | value (message : String)
  deriving DecidableEq, Repr

universe u v w in
/-- Folding steps whose errors are `f` of a step's is folding the steps, its error then `f` of theirs. -/
theorem ByteReader.foldlM_mapError {σ : Type u} {ε : Type v} {ε' : Type w} (f : ε → ε')
    (step : σ → UInt8 → Except ε σ) :
    ∀ (l : List UInt8) (s : σ), (l.foldlM step s).mapError f = l.foldlM (fun s x => (step s x).mapError f) s
  | [], _ => rfl
  | x :: l, s => by
    rw [List.foldlM_cons, List.foldlM_cons]
    cases step s x with
    | error _ => rfl
    | ok s' => exact ByteReader.foldlM_mapError f step l s'

universe u w in
/-- The reader of an `α` from a reader `r` of values: `r`'s steps, then the `α` that `fromValue?` reads `r`'s value
as; its errors say whether reading the bytes or reading their value failed. -/
def ByteReader.decode {α : Type w} [FromValue α] (r : ByteReader.{u} ReadError Value) : ByteReader.{u} DecodeError α where
  State := r.State
  start := r.start
  step s x := (r.step s x).mapError .read
  feed s b := (r.feed s b).mapError .read
  finish s := match r.finish s with
    | .error e => .error (.read e)
    | .ok v => (fromValue? v).mapError .value
  feed_eq s b := by rw [r.feed_eq]; exact ByteReader.foldlM_mapError _ r.step _ s

/-- Why a part of a framed text, a line of JSON Lines or an element of a JSON text sequence, reads as nothing. -/
inductive FrameError (ε : Type) where
  /-- The reader of a part refuses its bytes. -/
  | refused (error : ε)
  /-- The part has no line feed at its end, so it may have been cut short. -/
  | unended
  /-- Bytes come before the first record separator of a JSON text sequence. -/
  | unstarted
  deriving DecidableEq, Repr

/-- The text of why a part reads as nothing, with `text` that of the part reader's errors. -/
def FrameError.text {ε : Type} (text : ε → String) : FrameError ε → String
  | .refused e => text e
  | .unended => "no line feed at its end"
  | .unstarted => "bytes come before the first record separator"

universe u in
/-- Each line of `b` read by `f`: the bytes before each line feed; then, when bytes follow the last one, `unended`, as
the line they begin may have been cut short. -/
def readEachLine {ε : Type} {β : Type u} (f : ByteArray → Except ε β) (b : ByteArray) :
    Array (Except (FrameError ε) β) :=
  let parts : List (List UInt8) := b.data.toList.splitOn 10
  let ended : List (Except (FrameError ε) β) := if parts.getLast? = some [] then [] else [.error .unended]
  (parts.dropLast.map (fun l => (f ⟨l.toArray⟩).mapError FrameError.refused) ++ ended).toArray

universe u in
/-- Each element of the JSON text sequence `b` (RFC 7464) read by `f`: after each record separator (0x1E), the bytes
up to the next one, without the line feed that ends them, as RFC 7464 ends each element; so `f` reads an element's
text, as `readEachLine`'s reads a line's. An element that no line feed ends, an empty one among them, may have been
cut short (`unended`); bytes before the first separator are `unstarted`. -/
def readEachElement {ε : Type} {β : Type u} (f : ByteArray → Except ε β) (b : ByteArray) :
    Array (Except (FrameError ε) β) :=
  let element (e : List UInt8) : Except (FrameError ε) β :=
    if e.getLast? = some 10 then (f ⟨e.dropLast.toArray⟩).mapError FrameError.refused else .error .unended
  match b.data.toList.splitOn 30 with
  | [] => #[]
  | first :: elements =>
    let started : List (Except (FrameError ε) β) := if first = [] then [] else [.error .unstarted]
    (started ++ elements.map element).toArray

end ExactJSON
