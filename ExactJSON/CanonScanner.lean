module

public import ExactJSON.Canonical
public import ExactJSON.Render
public import ExactJSON.Rfc8259Reader
public import ExactJSON.Scanner

@[expose] public section

namespace ExactJSON

namespace CScan

inductive Escape where
  | none
  | backslash
  | unicode (count code : Nat)

inductive Order where
  | free
  | pre (rest : List Char)

inductive Phase where
  | minus
  | zero
  | whole
  | pointZero
  | point
  | zeros
  | small
  | fraction
  | exponent
  | expMinus
  | power

structure Num where
  token : List Char
  phase : Phase
  whole : Nat
  zeros : Nat
  frac : Nat
  lastZero : Bool

inductive Mode where
  | value
  | key
  | colon
  | after
  | literal (w : Scan.Word) (count : Nat)
  | number (n : Num)
  | string (key : Bool) (held : List Char) (escape : Escape) (order : Order)

inductive Frame where
  | array (items : List Value)
  | table (members : List (String × Value)) (key : Option String)

structure State where
  budget : Nat
  frames : List Frame
  result : Option Value
  mode : Mode

def raw (c : Char) : Bool := c != '"' && c != '\\' && !mustEscape c

def uCode (n : Nat) : Bool :=
  n ≤ 7 || n = 11 || (14 ≤ n && n ≤ 31) || (127 ≤ n && n ≤ 159) || n = 0x2028 || n = 0x2029

def uAny (lo hi : Nat) : Bool :=
  (lo ≤ 7 && lo ≤ hi) || (lo ≤ 11 && 11 ≤ hi) || (lo ≤ 31 && 14 ≤ hi && lo ≤ hi) ||
    (lo ≤ 159 && 127 ≤ hi && lo ≤ hi) || (lo ≤ 0x2028 && 0x2028 ≤ hi) || (lo ≤ 0x2029 && 0x2029 ≤ hi)

def short? (c : Char) : Option Char :=
  if c = '"' then some '"'
  else if c = '\\' then some '\\'
  else if c = 'b' then some '\x08'
  else if c = 't' then some '\t'
  else if c = 'n' then some '\n'
  else if c = 'f' then some '\x0c'
  else if c = 'r' then some '\r'
  else none

def lowerHex? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48) else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else none

def floor : Order → Nat
  | .pre (d :: _) => d.toNat
  | _ => 0

def Order.next : Order → Char → Option Order
  | .free, _ => some .free
  | .pre [], _ => some .free
  | .pre (d :: r), c => if d < c then some .free else if c = d then some (.pre r) else none

def Order.closes : Order → Bool
  | .free => true
  | .pre _ => false

def deliver (st : State) (v : Value) : State :=
  match st.frames with
  | [] => { st with result := some v, mode := .after }
  | .array items :: fs => { st with frames := .array (v :: items) :: fs, mode := .after }
  | .table ms key :: fs => { st with frames := .table (((key.getD ""), v) :: ms) key :: fs, mode := .after }

def closeArray (st : State) : Option State :=
  match st.frames with
  | .array items :: fs =>
    some (deliver { st with budget := st.budget + 1, frames := fs } (.array items.reverse.toArray))
  | _ => none

def closeTable (st : State) : Option State :=
  match st.frames with
  | .table ms _ :: fs => some (deliver { st with budget := st.budget + 1, frames := fs } (.table ms.reverse.toArray))
  | _ => none

def openFrame (st : State) (f : Frame) (m : Mode) : Option State :=
  if 0 < st.budget then some { st with budget := st.budget - 1, frames := f :: st.frames, mode := m } else none

def startNumber (c : Char) (p : Phase) (whole : Nat) : Mode :=
  .number ⟨[c], p, whole, 0, 0, c = '0'⟩

def startValue (st : State) (c : Char) : Option State :=
  if c = 'n' then some { st with mode := .literal .null 1 }
  else if c = 't' then some { st with mode := .literal .true 1 }
  else if c = 'f' then some { st with mode := .literal .false 1 }
  else if c = '"' then some { st with mode := .string false [] .none .free }
  else if c = '[' then openFrame st (.array []) .value
  else if c = '{' then openFrame st (.table [] none) .key
  else if c = '-' then some { st with mode := startNumber c .minus 0 }
  else if c = '0' then some { st with mode := startNumber c .zero 1 }
  else if c.isDigit then some { st with mode := startNumber c .whole 1 }
  else none

def stepValue (st : State) (c : Char) : Option State :=
  if c = ']' then
    match st.frames with
    | .array [] :: _ => closeArray st
    | _ => none
  else startValue st c

def keyOrder (frames : List Frame) : Order :=
  match frames with
  | .table _ (some k) :: _ => .pre k.toList
  | _ => .free

def stepKey (st : State) (c : Char) : Option State :=
  if c = '"' then some { st with mode := .string true [] .none (keyOrder st.frames) }
  else if c = '}' then
    match st.frames with
    | .table [] _ :: _ => closeTable st
    | _ => none
  else none

def stepColon (st : State) (c : Char) : Option State :=
  if c = ':' then some { st with mode := .value } else none

def stepAfter (st : State) (c : Char) : Option State :=
  match st.frames with
  | [] => none
  | .array _ :: _ => if c = ',' then some { st with mode := .value } else if c = ']' then closeArray st else none
  | .table _ _ :: _ => if c = ',' then some { st with mode := .key } else if c = '}' then closeTable st else none

def stepLiteral (st : State) (w : Scan.Word) (k : Nat) (c : Char) : Option State :=
  match w.chars[k]? with
  | some r =>
    if c = r then
      if k + 1 = w.chars.length then some (deliver st w.value) else some { st with mode := .literal w (k + 1) }
    else none
  | none => none

def closeKey (st : State) (s : String) : Option State :=
  match st.frames with
  | .table ms _ :: fs => some { st with frames := .table ms (some s) :: fs, mode := .colon }
  | _ => none

def closeString (st : State) (key : Bool) (held : List Char) (o : Order) : Option State :=
  if key then (if o.closes then closeKey st (String.ofList held.reverse) else none)
  else some (deliver st (.string (String.ofList held.reverse)))

def addChar (st : State) (key : Bool) (held : List Char) (o : Order) (c : Char) : Option State :=
  (o.next c).map fun o' => { st with mode := .string key (c :: held) .none o' }

def stepString (st : State) (key : Bool) (held : List Char) (e : Escape) (o : Order) (c : Char) : Option State :=
  match e with
  | .none =>
    if c = '"' then closeString st key held o
    else if c = '\\' then (if floor o ≤ 0x2029 then some { st with mode := .string key held .backslash o } else none)
    else if raw c then addChar st key held o c
    else none
  | .backslash =>
    if c = 'u' then some { st with mode := .string key held (.unicode 0 0) o }
    else
      match short? c with
      | some d => addChar st key held o d
      | none => none
  | .unicode n code =>
    match lowerHex? c with
    | none => none
    | some h =>
      if n = 3 then
        (if uCode (code * 16 + h) then addChar st key held o (Char.ofNat (code * 16 + h)) else none)
      else if uAny (max ((code * 16 + h) * 16 ^ (3 - n)) (floor o)) ((code * 16 + h + 1) * 16 ^ (3 - n) - 1) then
        some { st with mode := .string key held (.unicode (n + 1) (code * 16 + h)) o }
      else none

def numberChar (c : Char) : Bool := c.isDigit || c == '.' || c == 'e' || c == 'E' || c == '+' || c == '-'

def numFinal (n : Num) : Option Value :=
  match Rfc8259.numberValue n.token.reverse with
  | .ok v => if v.render.toList = n.token.reverse then some v else none
  | .error _ => none

inductive NumOut where
  | next (n : Num)
  | stop
  | dead

def numStep (n : Num) (c : Char) : NumOut :=
  if !numberChar c then .stop
  else
    let push (p : Phase) (n' : Num) : NumOut := .next { n' with token := c :: n.token, phase := p }
    match n.phase with
    | .minus =>
      if c = '0' then push .zero { n with whole := 1, lastZero := true }
      else if c.isDigit then push .whole { n with whole := 1, lastZero := false }
      else .dead
    | .zero => if c = '.' then push .pointZero n else .dead
    | .whole =>
      if c.isDigit then push .whole { n with whole := n.whole + 1 }
      else if c = '.' then (if n.whole ≤ 16 then push .point n else .dead)
      else .dead
    | .pointZero =>
      if c = '0' then push .zeros { n with zeros := 1 }
      else if c.isDigit then push .small { n with lastZero := false }
      else .dead
    | .point => if c.isDigit then push .fraction { n with frac := 1, lastZero := c = '0' } else .dead
    | .zeros =>
      if c = '0' then (if n.zeros < 3 then push .zeros { n with zeros := n.zeros + 1 } else .dead)
      else if c.isDigit then push .small { n with lastZero := false }
      else .dead
    | .small => if c.isDigit then push .small { n with lastZero := c = '0' } else .dead
    | .fraction =>
      if c.isDigit then push .fraction { n with frac := n.frac + 1, lastZero := c = '0' }
      else if c = 'e' then (if n.whole = 1 ∧ (!n.lastZero || n.frac = 1) then push .exponent n else .dead)
      else .dead
    | .exponent =>
      if c = '-' then push .expMinus n
      else if c.isDigit ∧ c ≠ '0' then push .power n
      else .dead
    | .expMinus => if c.isDigit ∧ c ≠ '0' then push .power n else .dead
    | .power => if c.isDigit then push .power n else .dead

def stepNumber (st : State) (n : Num) (c : Char) : Option State :=
  match numStep n c with
  | .next n' => some { st with mode := .number n' }
  | .stop => (numFinal n).bind fun v => stepAfter (deliver st v) c
  | .dead => none

def step (st : State) (c : Char) : Option State :=
  match st.mode with
  | .value => stepValue st c
  | .key => stepKey st c
  | .colon => stepColon st c
  | .after => stepAfter st c
  | .literal w k => stepLiteral st w k c
  | .number n => stepNumber st n c
  | .string key held e o => stepString st key held e o c

def start (maxDepth : Nat) : State := ⟨maxDepth, [], none, .value⟩

def run (st : State) (cs : List Char) : Option State := cs.foldlM step st

def flush (st : State) : Option State :=
  match st.mode with
  | .number n => (numFinal n).map (deliver st)
  | _ => some st

def done (st : State) : Option Value :=
  match st.mode, st.frames with
  | .after, [] => st.result
  | _, _ => none

def finish (st : State) : Option Value := (flush st).bind done

def rawAny (a hi : Nat) : Bool :=
  (a ≤ 0x2027 && 0xA0 ≤ hi && a ≤ hi) || (a ≤ 0xD7FF && 0x202A ≤ hi && a ≤ hi) ||
    (a ≤ 0x10FFFF && 0xE000 ≤ hi && a ≤ hi)

def stepRange (st : State) (lo hi : Nat) : Bool :=
  match st.mode with
  | .string _ _ .none o => rawAny (max lo (floor o)) hi
  | _ => false

end CScan

end ExactJSON
