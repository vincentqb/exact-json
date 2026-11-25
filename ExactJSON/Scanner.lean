module

public import ExactJSON.Rfc8259
public import Std.Data.TreeSet

@[expose] public section

namespace ExactJSON

namespace Scan

inductive Escape where
  | none
  | backslash
  | unicode (count code : Nat)
  | high (code : Nat)
  | highBackslash (code : Nat)
  | low (high count code : Nat)

inductive Phase where
  | minus
  | zero
  | whole
  | point
  | fraction
  | exponent
  | sign
  | power

structure Num where
  negative : Bool
  whole : List Char
  fraction : Option (List Char)
  minus : Bool
  power : Option (List Char)
  phase : Phase

inductive Word where
  | null
  | true
  | false

def Word.chars : Word → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .true => ['t', 'r', 'u', 'e']
  | .false => ['f', 'a', 'l', 's', 'e']

def Word.value : Word → Value
  | .null => .null
  | .true => .boolean Bool.true
  | .false => .boolean Bool.false

inductive Mode where
  | value
  | key
  | colon
  | after
  | literal (w : Word) (count : Nat)
  | number (n : Num)
  | string (key : Bool) (held : List Char) (escape : Escape)

inductive Frame where
  | array (items : List Value)
  | table (members : List (String × Value)) (keys : Std.TreeSet String compare) (key : String)

structure State where
  budget : Nat
  frames : List Frame
  result : Option Value
  mode : Mode

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def isExp (c : Char) : Bool := c == 'e' || c == 'E'

def isNumberChar (c : Char) : Bool := c.isDigit || c == '.' || isExp c || c == '+' || c == '-'

def sortMembers (ms : List (String × Value)) : List (String × Value) :=
  ms.mergeSort fun a b => decide (a.1 ≤ b.1)

def deliver (st : State) (v : Value) : State :=
  match st.frames with
  | [] => { st with result := some v, mode := .after }
  | .array items :: fs => { st with frames := .array (v :: items) :: fs, mode := .after }
  | .table ms keys key :: fs => { st with frames := .table ((key, v) :: ms) keys key :: fs, mode := .after }

def closeArray (st : State) : Option State :=
  match st.frames with
  | .array items :: fs => some (deliver { st with budget := st.budget + 1, frames := fs } (.array items.reverse.toArray))
  | _ => none

def closeTable (st : State) : Option State :=
  match st.frames with
  | .table ms _ _ :: fs =>
    some (deliver { st with budget := st.budget + 1, frames := fs } (.table (sortMembers ms.reverse).toArray))
  | _ => none

def openFrame (st : State) (f : Frame) (m : Mode) : Option State :=
  if 0 < st.budget then some { st with budget := st.budget - 1, frames := f :: st.frames, mode := m } else none

def startNumber (negative : Bool) (whole : List Char) (phase : Phase) : Mode :=
  .number ⟨negative, whole, none, false, none, phase⟩

def startValue (st : State) (c : Char) : Option State :=
  if c = 'n' then some { st with mode := .literal .null 1 }
  else if c = 't' then some { st with mode := .literal .true 1 }
  else if c = 'f' then some { st with mode := .literal .false 1 }
  else if c = '"' then some { st with mode := .string false [] .none }
  else if c = '[' then openFrame st (.array []) .value
  else if c = '{' then openFrame st (.table [] {} "") .key
  else if c = '-' then some { st with mode := startNumber true [] .minus }
  else if c = '0' then some { st with mode := startNumber false ['0'] .zero }
  else if c.isDigit then some { st with mode := startNumber false [c] .whole }
  else none

def stepValue (st : State) (c : Char) : Option State :=
  if isWs c then some st
  else if c = ']' then
    match st.frames with
    | .array [] :: _ => closeArray st
    | _ => none
  else startValue st c

def stepKey (st : State) (c : Char) : Option State :=
  if isWs c then some st
  else if c = '"' then some { st with mode := .string true [] .none }
  else if c = '}' then
    match st.frames with
    | .table [] _ _ :: _ => closeTable st
    | _ => none
  else none

def stepColon (st : State) (c : Char) : Option State :=
  if isWs c then some st else if c = ':' then some { st with mode := .value } else none

def stepAfter (st : State) (c : Char) : Option State :=
  if isWs c then some st
  else
    match st.frames with
    | [] => none
    | .array _ :: _ => if c = ',' then some { st with mode := .value } else if c = ']' then closeArray st else none
    | .table _ _ _ :: _ => if c = ',' then some { st with mode := .key } else if c = '}' then closeTable st else none

def stepLiteral (st : State) (w : Word) (k : Nat) (c : Char) : Option State :=
  match w.chars[k]? with
  | some r =>
    if c = r then
      if k + 1 = w.chars.length then some (deliver st w.value) else some { st with mode := .literal w (k + 1) }
    else none
  | none => none

def closeKey (budget : Nat) (frames : List Frame) (result : Option Value) (s : String) : Option State :=
  match frames with
  | .table ms keys _ :: fs => if keys.contains s then none else some ⟨budget, .table ms
    (keys.insert s) s :: fs, result, .colon⟩
  | _ => none

def closeString (st : State) (key : Bool) (held : List Char) : Option State :=
  if key then closeKey st.budget st.frames st.result (String.ofList held.reverse)
  else some (deliver st (.string (String.ofList held.reverse)))

def pairChar (high low : Nat) : Char := Char.ofNat (0x10000 + (high - 0xD800) * 0x400 + (low - 0xDC00))

def strStep (held : List Char) (e : Escape) (c : Char) : Option (List Char × Escape) :=
  match e with
  | .none =>
    if c = '\\' then some (held, .backslash)
    else if c.toNat < 0x20 then none
    else some (c :: held, .none)
  | .backslash =>
    if c = 'u' then some (held, .unicode 0 0)
    else (Rfc8259.unescape? c).map fun d => (d :: held, .none)
  | .unicode n code =>
    match Rfc8259.hexValue? c with
    | none => none
    | some h =>
      if n = 1 ∧ 0xDC ≤ code * 16 + h ∧ code * 16 + h ≤ 0xDF then none
      else if n < 3 then some (held, .unicode (n + 1) (code * 16 + h))
      else if 0xD800 ≤ code * 16 + h ∧ code * 16 + h < 0xDC00 then some (held, .high (code * 16 + h))
      else some (Char.ofNat (code * 16 + h) :: held, .none)
  | .high h => if c = '\\' then some (held, .highBackslash h) else none
  | .highBackslash h => if c = 'u' then some (held, .low h 0 0) else none
  | .low h n code =>
    match Rfc8259.hexValue? c with
    | none => none
    | some x =>
      if n = 0 then (if code * 16 + x = 0xD then some (held, .low h 1 (code * 16 + x)) else none)
      else if n = 1 then
        (if 0xDC ≤ code * 16 + x ∧ code * 16 + x ≤ 0xDF then some (held, .low h 2 (code * 16 + x)) else none)
      else if n = 2 then some (held, .low h 3 (code * 16 + x))
      else some (pairChar h (code * 16 + x) :: held, .none)

def stepString (st : State) (key : Bool) (held : List Char) (e : Escape) (c : Char) : Option State :=
  match e with
  | .none =>
    if c = '"' then closeString st key held
    else (strStep held .none c).map fun p => { st with mode := .string key p.1 p.2 }
  | e => (strStep held e c).map fun p => { st with mode := .string key p.1 p.2 }

def numValue (n : Num) : Value :=
  Rfc8259.numberOf n.negative n.whole.reverse (n.fraction.map List.reverse)
    (n.power.map fun ds =>
      if n.minus then -(Rfc8259.digitsValue ds.reverse : Int) else (Rfc8259.digitsValue ds.reverse : Int))

def canEnd : Phase → Bool
  | .zero | .whole | .fraction | .power => true
  | _ => false

def stopNumber (st : State) (n : Num) (c : Char) : Option State :=
  stepAfter (deliver st (numValue n)) c

inductive NumOut where
  | next (n : Num)
  | stop
  | dead

def numStep (n : Num) (c : Char) : NumOut :=
  match n.phase with
  | .minus =>
    if c = '0' then .next { n with whole := ['0'], phase := .zero }
    else if c.isDigit then .next { n with whole := [c], phase := .whole }
    else .dead
  | .zero =>
    if c = '.' then .next { n with fraction := some [], phase := .point }
    else if isExp c then .next { n with power := some [], phase := .exponent }
    else .stop
  | .whole =>
    if c.isDigit then .next { n with whole := c :: n.whole }
    else if c = '.' then .next { n with fraction := some [], phase := .point }
    else if isExp c then .next { n with power := some [], phase := .exponent }
    else .stop
  | .point => if c.isDigit then .next { n with fraction := some [c], phase := .fraction } else .dead
  | .fraction =>
    if c.isDigit then .next { n with fraction := n.fraction.map (c :: ·) }
    else if isExp c then .next { n with power := some [], phase := .exponent }
    else .stop
  | .exponent =>
    if c = '+' then .next { n with phase := .sign }
    else if c = '-' then .next { n with minus := true, phase := .sign }
    else if c.isDigit then .next { n with power := some [c], phase := .power }
    else .dead
  | .sign => if c.isDigit then .next { n with power := some [c], phase := .power } else .dead
  | .power => if c.isDigit then .next { n with power := n.power.map (c :: ·) } else .stop

def stepNumber (st : State) (n : Num) (c : Char) : Option State :=
  match numStep n c with
  | .next n' => some { st with mode := .number n' }
  | .stop => stopNumber st n c
  | .dead => none

def step (st : State) (c : Char) : Option State :=
  match st.mode with
  | .value => stepValue st c
  | .key => stepKey st c
  | .colon => stepColon st c
  | .after => stepAfter st c
  | .literal w k => stepLiteral st w k c
  | .number n => stepNumber st n c
  | .string key held e => stepString st key held e c

def start (maxDepth : Nat) : State := ⟨maxDepth, [], none, .value⟩

def run (st : State) (cs : List Char) : Option State := cs.foldlM step st

def flush (st : State) : Option State :=
  match st.mode with
  | .number n => if canEnd n.phase then some (deliver st (numValue n)) else none
  | _ => some st

def done (st : State) : Option Value :=
  match st.mode, st.frames with
  | .after, [] => st.result
  | _, _ => none

def finish (st : State) : Option Value := (flush st).bind done

end Scan

end ExactJSON
