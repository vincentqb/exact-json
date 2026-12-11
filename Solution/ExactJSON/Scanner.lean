module

public import ExactJSON.Canonical
public import ExactJSON.ReadSpec
public import Solution.ExactJSON.DigitAcc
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

def pairChar (high low : Nat) : Char := Char.ofNat (0x10000 + (high - 0xD800) * 0x400 + (low - 0xDC00))

@[inline] def strChar (held : String) (e : Escape) (c : Char) : Option (String × Escape) :=
  match e with
  | .none =>
    if c = '\\' then some (held, .backslash)
    else if c.toNat < 0x20 then none
    else some (held.push c, .none)
  | .backslash =>
    if c = 'u' then some (held, .unicode 0 0)
    else (Rfc8259.unescape? c).map fun d => (held.push d, .none)
  | .unicode n code =>
    match Rfc8259.hexValue? c with
    | none => none
    | some h =>
      if n = 1 ∧ 0xDC ≤ code * 16 + h ∧ code * 16 + h ≤ 0xDF then none
      else if n < 3 then some (held, .unicode (n + 1) (code * 16 + h))
      else if 0xD800 ≤ code * 16 + h ∧ code * 16 + h < 0xDC00 then some (held, .high (code * 16 + h))
      else some (held.push (Char.ofNat (code * 16 + h)), .none)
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
      else some (held.push (pairChar h (code * 16 + x)), .none)

def isNumberChar (c : Char) : Bool := c.isDigit || c == '.' || c == 'e' || c == 'E' || c == '+' || c == '-'

def isExp (c : Char) : Bool := c == 'e' || c == 'E'

inductive Phase where
  | minus
  | zero
  | whole
  | point
  | fraction
  | exponent
  | sign
  | power

/-- A number read so far: its sign; the digits of its whole part and then of its fraction, pushed; how many of these
the fraction has, once its point is read; whether its exponent is negative; the digits of its exponent, pushed, once
its `e` is read; and where it is in the grammar. -/
structure Num where
  negative : Bool
  digits : DigitAcc
  fraction : Option Nat
  minus : Bool
  power : Option DigitAcc
  phase : Phase

@[inline] def Num.step (n : Num) (c : Char) : Option Num :=
  match n.phase with
  | .minus =>
    if c = '0' then some { n with digits := DigitAcc.empty.push 10 (DigitAcc.digitValue c), phase := .zero }
    else if c.isDigit then some { n with digits := DigitAcc.empty.push 10 (DigitAcc.digitValue c), phase := .whole }
    else none
  | .zero =>
    if c = '.' then some { n with fraction := some 0, phase := .point }
    else if isExp c then some { n with power := some .empty, phase := .exponent }
    else none
  | .whole =>
    if c.isDigit then some { n with digits := n.digits.push 10 (DigitAcc.digitValue c) }
    else if c = '.' then some { n with fraction := some 0, phase := .point }
    else if isExp c then some { n with power := some .empty, phase := .exponent }
    else none
  | .point =>
    if c.isDigit then
      some { n with digits := n.digits.push 10 (DigitAcc.digitValue c), fraction := some 1, phase := .fraction }
    else none
  | .fraction =>
    if c.isDigit then
      some { n with digits := n.digits.push 10 (DigitAcc.digitValue c), fraction := n.fraction.map (· + 1) }
    else if isExp c then some { n with power := some .empty, phase := .exponent }
    else none
  | .exponent =>
    if c = '+' then some { n with phase := .sign }
    else if c = '-' then some { n with minus := true, phase := .sign }
    else if c.isDigit then
      some { n with power := some (DigitAcc.empty.push 10 (DigitAcc.digitValue c)), phase := .power }
    else none
  | .sign =>
    if c.isDigit then
      some { n with power := some (DigitAcc.empty.push 10 (DigitAcc.digitValue c)), phase := .power }
    else none
  | .power =>
    if c.isDigit then some { n with power := n.power.map (·.push 10 (DigitAcc.digitValue c)) } else none

def canEnd : Phase → Bool
  | .zero | .whole | .fraction | .power => true
  | _ => false

def Num.value (n : Num) : Value :=
  numberOfAcc n.negative n.digits n.fraction
    (n.power.map fun a => if n.minus then -(a.value 10 : Int) else (a.value 10 : Int))

@[inline] def Num.value? (n : Num) : Option Value := if canEnd n.phase then some n.value else none

@[inline] def numStart (c : Char) : Option Num :=
  if c = '-' then some ⟨true, .empty, none, false, none, .minus⟩
  else if c = '0' then some ⟨false, DigitAcc.empty.push 10 (DigitAcc.digitValue c), none, false, none, .zero⟩
  else if c.isDigit then some ⟨false, DigitAcc.empty.push 10 (DigitAcc.digitValue c), none, false, none, .whole⟩
  else none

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
  | string (key : Bool) (held : String) (escape : Escape)

inductive Frame where
  | array (items : List Value)
  | table (members : List (String × Value)) (keys : Std.TreeSet String compare) (key : String)

structure State where
  budget : Nat
  frames : List Frame
  result : Option Value
  mode : Mode

@[inline] def gap (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def keysAscend : List (String × Value) → Bool
  | a :: b :: rest => decide (a.1 ≤ b.1) && keysAscend (b :: rest)
  | _ => true

def sortMembers (ms : List (String × Value)) : List (String × Value) :=
  if keysAscend ms then ms else ms.mergeSort fun a b => decide (a.1 ≤ b.1)

private theorem keysAscend_pairwise : ∀ {ms : List (String × Value)}, keysAscend ms = true →
    ms.Pairwise (fun a b => decide (a.1 ≤ b.1) = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [keysAscend, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := keysAscend_pairwise h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · simpa using h.1
    · have hbx := List.rel_of_pairwise_cons ih hx'
      simp only [decide_eq_true_eq] at hbx ⊢
      exact Std.le_trans h.1 hbx

theorem sortMembers_eq_mergeSort (ms : List (String × Value)) :
    sortMembers ms = ms.mergeSort fun a b => decide (a.1 ≤ b.1) := by
  simp only [sortMembers]
  split
  · exact (List.mergeSort_of_pairwise (keysAscend_pairwise ‹_›)).symm
  · rfl

def keysDescend : List (String × Value) → Bool
  | a :: b :: rest => decide (b.1 < a.1) && keysDescend (b :: rest)
  | _ => true

/-- The table of `rest.reverse ++ (k, v) :: acc`, members whose keys strictly decrease in `(k, v) :: rest`: each member
waits for the next to give its lower bound, so the table is built from its last member up, in constant stack. -/
def buildDown (k : String) (v : Value) (acc : Members (some k)) :
    (rest : List (String × Value)) → keysDescend ((k, v) :: rest) = true → Members none
  | [], _ => .cons k rfl v acc
  | (k', v') :: rest, h =>
    have h' := (Bool.and_eq_true _ _).mp h
    buildDown k' v' (.cons k h'.1 v acc) rest h'.2

/-- The table of a table's members `ms`, the last read first: as they are when their keys came in increasing order,
sorted first otherwise. -/
def tableOfReversed : List (String × Value) → Members none
  | [] => .nil
  | (k, v) :: rest =>
    if h : keysDescend ((k, v) :: rest) then buildDown k v .nil rest h
    else
      match (sortMembers ((k, v) :: rest).reverse).reverse with
      | (k, v) :: rest =>
        if h : keysDescend ((k, v) :: rest) then buildDown k v .nil rest h
        else Members.ofSorted none ((k, v) :: rest).reverse
      | [] => .nil

@[inline] def addKey (keys : Std.TreeSet String compare) (s : String) : Option (Std.TreeSet String compare) :=
  if keys.contains s then none else some (keys.insert s)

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
    some (deliver { st with budget := st.budget + 1, frames := fs } (.table (tableOfReversed ms)))
  | _ => none

def openFrame (st : State) (f : Frame) (m : Mode) : Option State :=
  if 0 < st.budget then some { st with budget := st.budget - 1, frames := f :: st.frames, mode := m } else none

def startValue (st : State) (c : Char) : Option State :=
  if c = 'n' then some { st with mode := .literal .null 1 }
  else if c = 't' then some { st with mode := .literal .true 1 }
  else if c = 'f' then some { st with mode := .literal .false 1 }
  else if c = '"' then some { st with mode := .string false "" .none }
  else if c = '[' then openFrame st (.array []) .value
  else if c = '{' then openFrame st (.table [] {} "") .key
  else (numStart c).map fun n => { st with mode := .number n }

def stepValue (st : State) (c : Char) : Option State :=
  if gap c then some st
  else if c = ']' then
    match st.frames with
    | .array [] :: _ => closeArray st
    | _ => none
  else startValue st c

def stepKey (st : State) (c : Char) : Option State :=
  if gap c then some st
  else if c = '"' then some { st with mode := .string true "" .none }
  else if c = '}' then
    match st.frames with
    | .table [] _ _ :: _ => closeTable st
    | _ => none
  else none

def stepColon (st : State) (c : Char) : Option State :=
  if gap c then some st else if c = ':' then some { st with mode := .value } else none

def stepAfter (st : State) (c : Char) : Option State :=
  if gap c then some st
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

def closeKey (st : State) (s : String) : Option State :=
  match st.frames with
  | .table ms keys _ :: fs =>
    (addKey keys s).map fun keys' => { st with frames := .table ms keys' s :: fs, mode := .colon }
  | _ => none

def closeString (st : State) (key : Bool) (held : String) : Option State :=
  if key then closeKey st held else some (deliver st (.string held))

def strStep (st : State) (key : Bool) (held : String) (e : Escape) (c : Char) : Option State :=
  let st := { st with mode := .value }
  (strChar held e c).map fun p => { st with mode := .string key p.1 p.2 }

def stepString (st : State) (key : Bool) (held : String) (e : Escape) (c : Char) : Option State :=
  match e with
  | .none => if c = '"' then closeString st key held else strStep st key held e c
  | _ => strStep st key held e c

def stepNumber (st : State) (n : Num) (c : Char) : Option State :=
  let st := { st with mode := .value }
  if isNumberChar c then (n.step c).map fun n' => { st with mode := .number n' }
  else n.value?.bind fun v => stepAfter (deliver st v) c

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
  | .number n => n.value?.map (deliver st)
  | _ => some st

def done (st : State) : Option Value :=
  match st.mode, st.frames with
  | .after, [] => st.result
  | _, _ => none

def finish (st : State) : Option Value := (flush st).bind done

/-- Why `step st c` refuses `c`, when it does: the bound, `frames.length` then, when `c` opens an array or a table with
the budget spent; the name, when `c` ends a name that the table has; a surrogate, when RFC 8259's grammar takes `c` but
it leaves one unpaired: a character from U+0020 on after a high surrogate, the character of an escape that `unescape?`
takes after the backslash that follows a high surrogate, a hex digit that makes no low surrogate after a high one, the
second hex digit of a low surrogate after no high one; else RFC 8259's grammar. -/
@[inline] def refusal (st : State) (c : Char) : Refusal :=
  match st.mode with
  | .value => if (c = '[' ∨ c = '{') ∧ st.budget = 0 then .depth st.frames.length else .grammar
  | .string key _ e =>
    match e with
    | .none => if key ∧ c = '"' then .name else .grammar
    | .unicode n code =>
      if n = 1 ∧ (Rfc8259.hexValue? c).any (fun h => 0xDC ≤ code * 16 + h ∧ code * 16 + h ≤ 0xDF) then .surrogate
      else .grammar
    | .high _ => if 0x20 ≤ c.toNat then .surrogate else .grammar
    | .highBackslash _ => if (Rfc8259.unescape? c).isSome then .surrogate else .grammar
    | .low _ _ _ => if (Rfc8259.hexValue? c).isSome then .surrogate else .grammar
    | .backslash => .grammar
  | _ => .grammar

/-- Why the scanner refuses each character past ASCII that UTF-8 bytes may go on to make, when it does: a surrogate
when a high one is before them, else RFC 8259's grammar. -/
def refusalRange (st : State) : Refusal :=
  match st.mode with
  | .string _ _ (.high _) => .surrogate
  | _ => .grammar

def wide (lo hi : Nat) : Bool := (lo ≤ hi && lo ≤ 0xD7FF) || (lo ≤ hi && 0xE000 ≤ hi && lo ≤ 0x10FFFF)

def stepRange (st : State) (lo hi : Nat) : Bool :=
  match st.mode with
  | .string _ _ .none => wide lo hi
  | _ => false

end Scan

end ExactJSON
