module

public import ExactJSON.Canonical
public import ExactJSON.Render
public import ExactJSON.Rfc8259Reader
public import Std.Data.TreeSet
import ExactJSON.Utf8Laws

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

inductive Order where
  | free
  | pre (rest : List Char)

def floor : Order → Nat
  | .pre (d :: _) => d.toNat
  | _ => 0

@[inline] def Order.next : Order → Char → Option Order
  | .free, _ => some .free
  | .pre [], _ => some .free
  | .pre (d :: r), c => if d < c then some .free else if c = d then some (.pre r) else none

def Order.closes : Order → Bool
  | .free => true
  | .pre _ => false

def pairChar (high low : Nat) : Char := Char.ofNat (0x10000 + (high - 0xD800) * 0x400 + (low - 0xDC00))

@[inline] def anyChar (held : String) (e : Escape) (c : Char) : Option (String × Escape) :=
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

def hexUnit (n : Nat) : Nat := 16 ^ (3 - n)

def hexUnitFast : Nat → Nat
  | 0 => 4096
  | 1 => 256
  | 2 => 16
  | _ + 3 => 1

@[csimp] theorem hexUnit_eq_hexUnitFast : @hexUnit = @hexUnitFast := by
  funext n
  match n with
  | 0 | 1 | 2 => rfl
  | n + 3 => simp [hexUnit, hexUnitFast]

@[inline] def canonicalChar (held : String) (e : Escape) (o : Order) (c : Char) :
    Option (String × Escape × Order) :=
  match e with
  | .none =>
    if c = '\\' then (if floor o ≤ 0x2029 then some (held, .backslash, o) else none)
    else if raw c then (o.next c).map fun o' => (held.push c, .none, o')
    else none
  | .backslash =>
    if c = 'u' then some (held, .unicode 0 0, o)
    else
      match short? c with
      | some d => (o.next d).map fun o' => (held.push d, .none, o')
      | none => none
  | .unicode n code =>
    match lowerHex? c with
    | none => none
    | some h =>
      if n = 3 then
        (if uCode (code * 16 + h) then
          (o.next (Char.ofNat (code * 16 + h))).map fun o' => (held.push (Char.ofNat (code * 16 + h)), .none, o')
        else none)
      else if uAny (max ((code * 16 + h) * hexUnit n) (floor o)) ((code * 16 + h + 1) * hexUnit n - 1) then
        some (held, .unicode (n + 1) (code * 16 + h), o)
      else none
  | _ => none

@[inline] def strChar : Spelling → String → Escape → Order → Char → Option (String × Escape × Order)
  | .any, held, e, o, c => (anyChar held e c).map fun p => (p.1, p.2, o)
  | .canonical, held, e, o, c => canonicalChar held e o c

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

structure Num where
  negative : Bool
  whole : List Char
  fraction : Option (List Char)
  minus : Bool
  power : Option (List Char)
  phase : Phase

@[inline] def Num.step (n : Num) (c : Char) : Option Num :=
  match n.phase with
  | .minus =>
    if c = '0' then some { n with whole := ['0'], phase := .zero }
    else if c.isDigit then some { n with whole := [c], phase := .whole }
    else none
  | .zero =>
    if c = '.' then some { n with fraction := some [], phase := .point }
    else if isExp c then some { n with power := some [], phase := .exponent }
    else none
  | .whole =>
    if c.isDigit then some { n with whole := c :: n.whole }
    else if c = '.' then some { n with fraction := some [], phase := .point }
    else if isExp c then some { n with power := some [], phase := .exponent }
    else none
  | .point => if c.isDigit then some { n with fraction := some [c], phase := .fraction } else none
  | .fraction =>
    if c.isDigit then some { n with fraction := n.fraction.map (c :: ·) }
    else if isExp c then some { n with power := some [], phase := .exponent }
    else none
  | .exponent =>
    if c = '+' then some { n with phase := .sign }
    else if c = '-' then some { n with minus := true, phase := .sign }
    else if c.isDigit then some { n with power := some [c], phase := .power }
    else none
  | .sign => if c.isDigit then some { n with power := some [c], phase := .power } else none
  | .power => if c.isDigit then some { n with power := n.power.map (c :: ·) } else none

def canEnd : Phase → Bool
  | .zero | .whole | .fraction | .power => true
  | _ => false

def Num.value (n : Num) : Value :=
  Rfc8259.numberOf n.negative n.whole.reverse (n.fraction.map List.reverse)
    (n.power.map fun ds =>
      if n.minus then -(Rfc8259.digitsValue ds.reverse : Int) else (Rfc8259.digitsValue ds.reverse : Int))

inductive Figure.Phase where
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

structure Figure where
  token : List Char
  phase : Figure.Phase
  whole : Nat
  zeros : Nat
  frac : Nat
  lastZero : Bool

@[inline] def Figure.step (n : Figure) (c : Char) : Option Figure :=
  let push (p : Figure.Phase) (n' : Figure) : Option Figure := some { n' with token := c :: n.token, phase := p }
  match n.phase with
  | .minus =>
    if c = '0' then push .zero { n with whole := 1, lastZero := true }
    else if c.isDigit then push .whole { n with whole := 1, lastZero := false }
    else none
  | .zero => if c = '.' then push .pointZero n else none
  | .whole =>
    if c.isDigit then push .whole { n with whole := n.whole + 1 }
    else if c = '.' then (if n.whole ≤ 16 then push .point n else none)
    else none
  | .pointZero =>
    if c = '0' then push .zeros { n with zeros := 1 }
    else if c.isDigit then push .small { n with lastZero := false }
    else none
  | .point => if c.isDigit then push .fraction { n with frac := 1, lastZero := c = '0' } else none
  | .zeros =>
    if c = '0' then (if n.zeros < 3 then push .zeros { n with zeros := n.zeros + 1 } else none)
    else if c.isDigit then push .small { n with lastZero := false }
    else none
  | .small => if c.isDigit then push .small { n with lastZero := c = '0' } else none
  | .fraction =>
    if c.isDigit then push .fraction { n with frac := n.frac + 1, lastZero := c = '0' }
    else if c = 'e' then (if n.whole = 1 ∧ (!n.lastZero || n.frac = 1) then push .exponent n else none)
    else none
  | .exponent =>
    if c = '-' then push .expMinus n
    else if c.isDigit ∧ c ≠ '0' then push .power n
    else none
  | .expMinus => if c.isDigit ∧ c ≠ '0' then push .power n else none
  | .power => if c.isDigit then push .power n else none

def Figure.value? (n : Figure) : Option Value :=
  match Rfc8259.numberValue n.token.reverse with
  | .ok v => if v.render.toList = n.token.reverse then some v else none
  | .error _ => none

def Figure.valueFast? (n : Figure) : Option Value :=
  match Rfc8259.numberValue n.token.reverse with
  | .ok v => if v.render == String.ofList n.token.reverse then some v else none
  | .error _ => none

@[csimp] theorem Figure.value?_eq_valueFast? : @Figure.value? = @Figure.valueFast? := by
  funext n
  unfold Figure.value? Figure.valueFast?
  split
  · next v hv =>
    have he : (v.render == String.ofList n.token.reverse) = decide (v.render.toList = n.token.reverse) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro h; rw [h, String.toList_ofList]
      · intro h; rw [← h, String.ofList_toList]
    rw [he]
    by_cases hc : v.render.toList = n.token.reverse <;> simp [hc]
  · rfl

inductive Numeral where
  | any (n : Num)
  | canonical (n : Figure)

@[inline] def Numeral.step : Numeral → Char → Option Numeral
  | .any n, c => (n.step c).map .any
  | .canonical n, c => (n.step c).map .canonical

@[inline] def Numeral.value? : Numeral → Option Value
  | .any n => if canEnd n.phase then some n.value else none
  | .canonical n => n.value?

@[inline] def numStart : Spelling → Char → Option Numeral
  | .any, c =>
    if c = '-' then some (.any ⟨true, [], none, false, none, .minus⟩)
    else if c = '0' then some (.any ⟨false, ['0'], none, false, none, .zero⟩)
    else if c.isDigit then some (.any ⟨false, [c], none, false, none, .whole⟩)
    else none
  | .canonical, c =>
    if c = '-' then some (.canonical ⟨['-'], .minus, 0, 0, 0, false⟩)
    else if c = '0' then some (.canonical ⟨['0'], .zero, 1, 0, 0, true⟩)
    else if c.isDigit then some (.canonical ⟨[c], .whole, 1, 0, 0, false⟩)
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
  | number (n : Numeral)
  | string (key : Bool) (held : String) (escape : Escape) (order : Order)

inductive Frame where
  | array (items : List Value)
  | table (members : List (String × Value)) (keys : Std.TreeSet String compare) (key : String)

structure State where
  spelling : Spelling
  budget : Nat
  frames : List Frame
  result : Option Value
  mode : Mode

@[inline] def gap : Spelling → Char → Bool
  | .any, c => c == ' ' || c == '\t' || c == '\n' || c == '\r'
  | .canonical, _ => false

def sortMembers (ms : List (String × Value)) : List (String × Value) :=
  ms.mergeSort fun a b => decide (a.1 ≤ b.1)

def keysAscend : List (String × Value) → Bool
  | a :: b :: rest => decide (a.1 ≤ b.1) && keysAscend (b :: rest)
  | _ => true

def sortMembersFast (ms : List (String × Value)) : List (String × Value) :=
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

@[csimp] theorem sortMembers_eq_sortMembersFast : @sortMembers = @sortMembersFast := by
  funext ms
  simp only [sortMembers, sortMembersFast]
  split
  · exact List.mergeSort_of_pairwise (keysAscend_pairwise ‹_›)
  · rfl

def arrange : Spelling → List (String × Value) → List (String × Value)
  | .any, ms => sortMembers ms
  | .canonical, ms => ms

@[inline] def addKey : Spelling → Std.TreeSet String compare → String → Option (Std.TreeSet String compare)
  | .any, keys, s => if keys.contains s then none else some (keys.insert s)
  | .canonical, keys, _ => some keys

@[inline] def keyOrder : Spelling → List Frame → Order
  | .canonical, .table ((k, _) :: _) _ _ :: _ => .pre k.toList
  | _, _ => .free

end Scan

end ExactJSON

end

public section

namespace ExactJSON

namespace Scan

private def asciiFrom (b : ByteArray) : Nat → List Char → Option (List Char)
  | 0, acc => some acc
  | i + 1, acc =>
    if h : i < b.size then (if b[i].toNat < 0x80 then asciiFrom b i (Char.ofNat b[i].toNat :: acc) else none) else none

private theorem asciiFrom_some (b : ByteArray) : ∀ (n : Nat) (acc l : List Char), n ≤ b.size →
    asciiFrom b n acc = some l →
      (∀ x ∈ b.data.toList.take n, x.toNat < 0x80) ∧
        l = (b.data.toList.take n).map (fun x => Char.ofNat x.toNat) ++ acc
  | 0, acc, l, _, h => by
    simp only [asciiFrom, Option.some.injEq] at h
    subst h
    simp
  | n + 1, acc, l, hn, h => by
    have hlt : n < b.size := by omega
    have hlen : n < b.data.toList.length := by simpa using hlt
    simp only [asciiFrom, dite_eq_left hlt] at h
    split at h
    · next hx =>
      obtain ⟨h1, h2⟩ := asciiFrom_some b n _ l (by omega) h
      have ht : b.data.toList.take (n + 1) = b.data.toList.take n ++ [b[n]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlen]
        rfl
      rw [ht]
      refine ⟨fun x hx' => ?_, ?_⟩
      · rcases List.mem_append.mp hx' with hx' | hx'
        · exact h1 x hx'
        · rw [List.mem_singleton.mp hx']
          exact hx
      · rw [h2, List.map_append, List.append_assoc]
        rfl
    · cases h

@[inline] def keyOrderFast : Spelling → List Frame → Order
  | .canonical, .table ((k, _) :: _) _ _ :: _ => .pre ((asciiFrom k.toUTF8 k.toUTF8.size []).getD k.toList)
  | _, _ => .free

@[csimp] theorem keyOrder_eq_keyOrderFast : @keyOrder = @keyOrderFast := by
  funext sp fs
  match sp, fs with
  | .canonical, .table ((k, v) :: ms) keys key :: fs =>
    simp only [keyOrder, keyOrderFast]
    congr 1
    cases h : asciiFrom k.toUTF8 k.toUTF8.size [] with
    | none => rfl
    | some l =>
      simp only [Option.getD_some]
      obtain ⟨hall, rfl⟩ := asciiFrom_some k.toUTF8 _ [] l (Nat.le_refl _) h
      have htk : k.toUTF8.data.toList.take k.toUTF8.size = k.toUTF8.data.toList :=
        List.take_of_length_le (by simp)
      rw [htk] at hall
      rw [htk, List.append_nil]
      rw [Utf8.toList_toUTF8] at hall ⊢
      exact (Utf8.encode_map_ascii k.toList hall).symm
  | .canonical, [] => rfl
  | .canonical, .table [] _ _ :: _ => rfl
  | .canonical, .array _ :: _ => rfl
  | .any, _ => rfl

end Scan

end ExactJSON

end

@[expose] public section

namespace ExactJSON

namespace Scan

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
    some (deliver { st with budget := st.budget + 1, frames := fs } (.table (arrange st.spelling ms.reverse).toArray))
  | _ => none

def openFrame (st : State) (f : Frame) (m : Mode) : Option State :=
  if 0 < st.budget then some { st with budget := st.budget - 1, frames := f :: st.frames, mode := m } else none

def startValue (st : State) (c : Char) : Option State :=
  if c = 'n' then some { st with mode := .literal .null 1 }
  else if c = 't' then some { st with mode := .literal .true 1 }
  else if c = 'f' then some { st with mode := .literal .false 1 }
  else if c = '"' then some { st with mode := .string false "" .none .free }
  else if c = '[' then openFrame st (.array []) .value
  else if c = '{' then openFrame st (.table [] {} "") .key
  else (numStart st.spelling c).map fun n => { st with mode := .number n }

def stepValue (st : State) (c : Char) : Option State :=
  if gap st.spelling c then some st
  else if c = ']' then
    match st.frames with
    | .array [] :: _ => closeArray st
    | _ => none
  else startValue st c

def stepKey (st : State) (c : Char) : Option State :=
  if gap st.spelling c then some st
  else if c = '"' then some { st with mode := .string true "" .none (keyOrder st.spelling st.frames) }
  else if c = '}' then
    match st.frames with
    | .table [] _ _ :: _ => closeTable st
    | _ => none
  else none

def stepColon (st : State) (c : Char) : Option State :=
  if gap st.spelling c then some st else if c = ':' then some { st with mode := .value } else none

def stepAfter (st : State) (c : Char) : Option State :=
  if gap st.spelling c then some st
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
    (addKey st.spelling keys s).map fun keys' => { st with frames := .table ms keys' s :: fs, mode := .colon }
  | _ => none

def closeString (st : State) (key : Bool) (held : String) (o : Order) : Option State :=
  if key then (if o.closes then closeKey st held else none)
  else some (deliver st (.string held))

def strStep (st : State) (key : Bool) (held : String) (e : Escape) (o : Order) (c : Char) : Option State :=
  let st := { st with mode := .value }
  (strChar st.spelling held e o c).map fun p => { st with mode := .string key p.1 p.2.1 p.2.2 }

def stepString (st : State) (key : Bool) (held : String) (e : Escape) (o : Order) (c : Char) : Option State :=
  match e with
  | .none => if c = '"' then closeString st key held o else strStep st key held e o c
  | _ => strStep st key held e o c

def stepNumber (st : State) (n : Numeral) (c : Char) : Option State :=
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
  | .string key held e o => stepString st key held e o c

def start (sp : Spelling) (maxDepth : Nat) : State := ⟨sp, maxDepth, [], none, .value⟩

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

def wide : Spelling → Nat → Nat → Bool
  | .any, lo, hi => (lo ≤ hi && lo ≤ 0xD7FF) || (lo ≤ hi && 0xE000 ≤ hi && lo ≤ 0x10FFFF)
  | .canonical, lo, hi =>
    (lo ≤ 0x2027 && 0xA0 ≤ hi && lo ≤ hi) || (lo ≤ 0xD7FF && 0x202A ≤ hi && lo ≤ hi) ||
      (lo ≤ 0x10FFFF && 0xE000 ≤ hi && lo ≤ hi)

def stepRange (st : State) (lo hi : Nat) : Bool :=
  match st.spelling, st.mode with
  | .any, .string _ _ .none _ => wide .any lo hi
  | .canonical, .string _ _ .none o => wide .canonical (max lo (floor o)) hi
  | _, _ => false

end Scan

end ExactJSON
