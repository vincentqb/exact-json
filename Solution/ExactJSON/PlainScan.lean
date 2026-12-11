module

public import Solution.ExactJSON.ScannerLaws

/-!
What the scanner refuses by RFC 8259's grammar, no JSON text goes on with; and what it refuses as leaving a surrogate
unpaired, no JSON text whose strings pair goes on with: the reasons `refusal` and `refusalRange` give, that
`reader_run` needs of `readSpec`'s `grammar` and `surrogate`.
-/

public section

namespace ExactJSON

namespace Scan

open Rfc8259 (Plain Paired PairedItems PairedFields Tree Node Items Fields Units Quoted Ws Chars decodeUtf16 hexValue?
  unescape? hex4?)

/-! The proofs go through a recognizer of RFC 8259's texts that holds no data: the scanner's modes and the kinds of its
frames, each with whether it is still empty, but no budget, names or values. With `pairs` it tells, as the scanner
does, whether the surrogates of each string pair; without, a surrogate's escape is a unit as any other. It steps as
the scanner does, so after the characters that the scanner read it is at what it keeps of the scanner's state; it
refuses what the scanner refuses by the grammar, and with `pairs` what the scanner refuses as a surrogate; and it
reads each JSON text, and with `pairs` each whose strings pair. -/

/-- A frame of the recognizer: an array or an object, and whether nothing is in it yet. -/
private inductive RF where
  | arr (empty : Bool)
  | obj (empty : Bool)

/-- Where the recognizer is: the scanner's modes, with a number's phase and a string's escape but none of what they
hold. -/
private inductive RM where
  | value
  | key
  | colon
  | after
  | literal (w : Word) (k : Nat)
  | number (p : Phase)
  | string (key : Bool) (e : Escape)

/-- The recognizer's state: its frames, the innermost first, and where it is. -/
private structure RS where
  frames : List RF
  mode : RM

/-- The phase that a number begins with, as `numStart`'s. -/
private def phStart (c : Char) : Option Phase :=
  if c = '-' then some .minus else if c = '0' then some .zero else if c.isDigit then some .whole else none

/-- The phase that a number goes on to, as `Num.step`'s. -/
private def phStep : Phase → Char → Option Phase
  | .minus, c => if c = '0' then some .zero else if c.isDigit then some .whole else none
  | .zero, c => if c = '.' then some .point else if isExp c then some .exponent else none
  | .whole, c =>
    if c.isDigit then some .whole else if c = '.' then some .point else if isExp c then some .exponent else none
  | .point, c => if c.isDigit then some .fraction else none
  | .fraction, c => if c.isDigit then some .fraction else if isExp c then some .exponent else none
  | .exponent, c =>
    if c = '+' then some .sign else if c = '-' then some .sign else if c.isDigit then some .power else none
  | .sign, c => if c.isDigit then some .power else none
  | .power, c => if c.isDigit then some .power else none

/-- A string's escapes by RFC 8259's grammar alone, where `\uXXXX` is a unit whatever its code. -/
private def looseStep : Escape → Char → Option Escape
  | .none, c => if c = '\\' then some .backslash else if c.toNat < 0x20 then none else some .none
  | .backslash, c => if c = 'u' then some (.unicode 0 0) else (unescape? c).map fun _ => .none
  | .unicode n code, c => (hexValue? c).map fun h => if n < 3 then .unicode (n + 1) (code * 16 + h) else .none
  | _, _ => none

/-- A string's escapes: with `pairs`, the scanner's, which pair surrogates; without, RFC 8259's alone. -/
private def escStep : Bool → Escape → Char → Option Escape
  | true, e, c => (strChar "" e c).map Prod.snd
  | false, e, c => looseStep e c

/-- The frames once a value ends in the innermost, which is no longer empty. -/
private def rdel : List RF → List RF
  | [] => []
  | .arr _ :: fs => .arr false :: fs
  | .obj _ :: fs => .obj false :: fs

private def rAfter (fs : List RF) (c : Char) : Option RS :=
  if gap c then some ⟨fs, .after⟩
  else
    match fs with
    | [] => none
    | .arr e :: fs' =>
      if c = ',' then some ⟨.arr e :: fs', .value⟩ else if c = ']' then some ⟨rdel fs', .after⟩ else none
    | .obj e :: fs' =>
      if c = ',' then some ⟨.obj e :: fs', .key⟩ else if c = '}' then some ⟨rdel fs', .after⟩ else none

private def rValue (fs : List RF) (c : Char) : Option RS :=
  if gap c then some ⟨fs, .value⟩
  else if c = ']' then
    match fs with
    | .arr true :: fs' => some ⟨rdel fs', .after⟩
    | _ => none
  else if c = 'n' then some ⟨fs, .literal .null 1⟩
  else if c = 't' then some ⟨fs, .literal .true 1⟩
  else if c = 'f' then some ⟨fs, .literal .false 1⟩
  else if c = '"' then some ⟨fs, .string false .none⟩
  else if c = '[' then some ⟨.arr true :: fs, .value⟩
  else if c = '{' then some ⟨.obj true :: fs, .key⟩
  else (phStart c).map fun p => ⟨fs, .number p⟩

private def rKey (fs : List RF) (c : Char) : Option RS :=
  if gap c then some ⟨fs, .key⟩
  else if c = '"' then some ⟨fs, .string true .none⟩
  else if c = '}' then
    match fs with
    | .obj true :: fs' => some ⟨rdel fs', .after⟩
    | _ => none
  else none

private def rColon (fs : List RF) (c : Char) : Option RS :=
  if gap c then some ⟨fs, .colon⟩ else if c = ':' then some ⟨fs, .value⟩ else none

private def rLiteral (fs : List RF) (w : Word) (k : Nat) (c : Char) : Option RS :=
  match w.chars[k]? with
  | some r =>
    if c = r then (if k + 1 = w.chars.length then some ⟨rdel fs, .after⟩ else some ⟨fs, .literal w (k + 1)⟩)
    else none
  | none => none

private def rNumber (fs : List RF) (p : Phase) (c : Char) : Option RS :=
  if isNumberChar c then (phStep p c).map fun p' => ⟨fs, .number p'⟩
  else if canEnd p then rAfter (rdel fs) c else none

private def rString (pairs : Bool) (fs : List RF) (key : Bool) (e : Escape) (c : Char) : Option RS :=
  match e with
  | .none =>
    if c = '"' then (if key then some ⟨fs, .colon⟩ else some ⟨rdel fs, .after⟩)
    else (escStep pairs .none c).map fun e' => ⟨fs, .string key e'⟩
  | e => (escStep pairs e c).map fun e' => ⟨fs, .string key e'⟩

/-- The state that the recognizer goes on to with a character, as `step` does, if it goes on. -/
private def rStep (pairs : Bool) (s : RS) (c : Char) : Option RS :=
  match s.mode with
  | .value => rValue s.frames c
  | .key => rKey s.frames c
  | .colon => rColon s.frames c
  | .after => rAfter s.frames c
  | .literal w k => rLiteral s.frames w k c
  | .number p => rNumber s.frames p c
  | .string key e => rString pairs s.frames key e c

private def rRun (pairs : Bool) (s : RS) (cs : List Char) : Option RS := cs.foldlM (rStep pairs) s

/-- The state once a number that the recognizer is in ends, as `flush` does. -/
private def rFlush (s : RS) : Option RS :=
  match s.mode with
  | .number p => if canEnd p then some ⟨rdel s.frames, .after⟩ else none
  | _ => some s

/-! What the recognizer keeps of the scanner's state. -/

private def forgetF : Frame → RF
  | .array items => .arr items.isEmpty
  | .table ms _ _ => .obj ms.isEmpty

/-- A scanner's escape as the recognizer's: the same with `pairs`; without, a surrogate's as any unit's, a high one
done once its digits are. -/
private def forgetE : Bool → Escape → Escape
  | true, e => e
  | false, .high _ => .none
  | false, .highBackslash _ => .backslash
  | false, .low _ n code => .unicode n code
  | false, e => e

private def forgetM (pairs : Bool) : Mode → RM
  | .value => .value
  | .key => .key
  | .colon => .colon
  | .after => .after
  | .literal w k => .literal w k
  | .number n => .number n.phase
  | .string key _ e => .string key (forgetE pairs e)

/-- What the recognizer keeps of the scanner's state: the kind of each frame and whether it is empty, and the mode. -/
private def forget (pairs : Bool) (st : State) : RS := ⟨st.frames.map forgetF, forgetM pairs st.mode⟩

@[simp] private theorem forgetE_none (p : Bool) : forgetE p .none = .none := by cases p <;> rfl

@[simp] private theorem forgetE_backslash (p : Bool) : forgetE p .backslash = .backslash := by cases p <;> rfl

@[simp] private theorem forgetE_unicode (p : Bool) (n code : Nat) : forgetE p (.unicode n code) = .unicode n code := by
  cases p <;> rfl

/-! The recognizer steps as the scanner does. -/

private theorem phStart_eq (c : Char) : (numStart c).map Num.phase = phStart c := by
  unfold numStart phStart
  simp only [apply_ite (Option.map Num.phase), Option.map_some, Option.map_none]

private theorem phStep_eq (n : Num) (c : Char) : (n.step c).map Num.phase = phStep n.phase c := by
  unfold Num.step
  cases n.phase <;> simp only [phStep, apply_ite (Option.map Num.phase), Option.map_some, Option.map_none]

private theorem strChar_snd (held held' : String) (e : Escape) (c : Char) :
    (strChar held e c).map Prod.snd = (strChar held' e c).map Prod.snd := by
  cases e <;> simp only [strChar]
  case none => simp only [apply_ite (Option.map Prod.snd), Option.map_some, Option.map_none]
  case backslash => simp only [apply_ite (Option.map Prod.snd), Option.map_some, Option.map_map, Function.comp_def]
  case unicode => cases hexValue? c <;> simp only [apply_ite (Option.map Prod.snd), Option.map_some, Option.map_none]
  case high => simp only [apply_ite (Option.map Prod.snd), Option.map_some, Option.map_none]
  case highBackslash => simp only [apply_ite (Option.map Prod.snd), Option.map_some, Option.map_none]
  case low => cases hexValue? c <;> simp only [apply_ite (Option.map Prod.snd), Option.map_some, Option.map_none]

private theorem forget_deliver (p : Bool) (st : State) (v : Value) :
    forget p (deliver st v) = ⟨rdel (st.frames.map forgetF), .after⟩ := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

private theorem frames_deliver (st : State) (v : Value) :
    (deliver st v).frames.map forgetF = rdel (st.frames.map forgetF) :=
  congrArg RS.frames (forget_deliver false st v)

private theorem sim_after {p : Bool} {st st' : State} {c : Char} (hm : st.mode = .after)
    (h : stepAfter st c = some st') : rAfter (st.frames.map forgetF) c = some (forget p st') := by
  rcases st with ⟨b, fs, r, m⟩
  simp only at hm
  subst hm
  unfold stepAfter at h
  unfold rAfter
  by_cases hg : gap c = true
  · rw [ite_eq_left hg] at h ⊢
    cases h
    rfl
  rw [ite_eq_right hg] at h ⊢
  cases fs with
  | nil => cases h
  | cons f fs =>
    cases f with
    | array items =>
      simp only [List.map_cons, forgetF] at h ⊢
      by_cases h1 : c = ','
      · rw [ite_eq_left h1] at h ⊢
        cases h
        rfl
      rw [ite_eq_right h1] at h ⊢
      by_cases h2 : c = ']'
      · rw [ite_eq_left h2] at h ⊢
        simp only [closeArray, Option.some.injEq] at h
        subst h
        rw [forget_deliver]
      rw [ite_eq_right h2] at h
      cases h
    | table ms keys key =>
      simp only [List.map_cons, forgetF] at h ⊢
      by_cases h1 : c = ','
      · rw [ite_eq_left h1] at h ⊢
        cases h
        rfl
      rw [ite_eq_right h1] at h ⊢
      by_cases h2 : c = '}'
      · rw [ite_eq_left h2] at h ⊢
        simp only [closeTable, Option.some.injEq] at h
        subst h
        rw [forget_deliver]
      rw [ite_eq_right h2] at h
      cases h

private theorem sim_value {p : Bool} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char} {st' : State}
    (h : stepValue ⟨b, fs, r, .value⟩ c = some st') : rValue (fs.map forgetF) c = some (forget p st') := by
  unfold stepValue at h
  unfold rValue
  by_cases hg : gap c = true
  · rw [ite_eq_left hg] at h ⊢
    cases h
    rfl
  rw [ite_eq_right hg] at h ⊢
  by_cases h1 : c = ']'
  · rw [ite_eq_left h1] at h ⊢
    cases fs with
    | nil => cases h
    | cons f fs =>
      cases f with
      | array items =>
        cases items with
        | nil =>
          simp only [closeArray, Option.some.injEq] at h
          subst h
          rw [forget_deliver]
          rfl
        | cons x xs => cases h
      | table ms keys key => cases h
  rw [ite_eq_right h1] at h ⊢
  unfold startValue at h
  by_cases h2 : c = 'n'
  · rw [ite_eq_left h2] at h ⊢
    cases h
    rfl
  rw [ite_eq_right h2] at h ⊢
  by_cases h3 : c = 't'
  · rw [ite_eq_left h3] at h ⊢
    cases h
    rfl
  rw [ite_eq_right h3] at h ⊢
  by_cases h4 : c = 'f'
  · rw [ite_eq_left h4] at h ⊢
    cases h
    rfl
  rw [ite_eq_right h4] at h ⊢
  by_cases h5 : c = '"'
  · rw [ite_eq_left h5] at h ⊢
    cases h
    simp [forget, forgetM]
  rw [ite_eq_right h5] at h ⊢
  by_cases h6 : c = '['
  · rw [ite_eq_left h6] at h ⊢
    unfold openFrame at h
    split at h
    · cases h
      rfl
    · cases h
  rw [ite_eq_right h6] at h ⊢
  by_cases h7 : c = '{'
  · rw [ite_eq_left h7] at h ⊢
    unfold openFrame at h
    split at h
    · cases h
      rfl
    · cases h
  rw [ite_eq_right h7] at h ⊢
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [← phStart_eq, hn]
  rfl

private theorem sim_key {p : Bool} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char} {st' : State}
    (h : stepKey ⟨b, fs, r, .key⟩ c = some st') : rKey (fs.map forgetF) c = some (forget p st') := by
  unfold stepKey at h
  unfold rKey
  by_cases hg : gap c = true
  · rw [ite_eq_left hg] at h ⊢
    cases h
    rfl
  rw [ite_eq_right hg] at h ⊢
  by_cases h1 : c = '"'
  · rw [ite_eq_left h1] at h ⊢
    cases h
    simp [forget, forgetM]
  rw [ite_eq_right h1] at h ⊢
  by_cases h2 : c = '}'
  · rw [ite_eq_left h2] at h ⊢
    cases fs with
    | nil => cases h
    | cons f fs =>
      cases f with
      | array items => cases h
      | table ms keys key =>
        cases ms with
        | nil =>
          simp only [closeTable, Option.some.injEq] at h
          subst h
          rw [forget_deliver]
          rfl
        | cons x xs => cases h
  rw [ite_eq_right h2] at h
  cases h

private theorem sim_colon {p : Bool} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char} {st' : State}
    (h : stepColon ⟨b, fs, r, .colon⟩ c = some st') : rColon (fs.map forgetF) c = some (forget p st') := by
  unfold stepColon at h
  unfold rColon
  by_cases hg : gap c = true
  · rw [ite_eq_left hg] at h ⊢
    cases h
    rfl
  rw [ite_eq_right hg] at h ⊢
  by_cases h1 : c = ':'
  · rw [ite_eq_left h1] at h ⊢
    cases h
    rfl
  rw [ite_eq_right h1] at h
  cases h

private theorem sim_literal {p : Bool} {b : Nat} {fs : List Frame} {r : Option Value} {w : Word} {k : Nat} {c : Char}
    {st' : State} (h : stepLiteral ⟨b, fs, r, .literal w k⟩ w k c = some st') :
    rLiteral (fs.map forgetF) w k c = some (forget p st') := by
  unfold stepLiteral at h
  unfold rLiteral
  cases hk : w.chars[k]? with
  | none => simp only [hk] at h; cases h
  | some x =>
    simp only [hk] at h ⊢
    by_cases h1 : c = x
    · rw [ite_eq_left h1] at h ⊢
      by_cases h2 : k + 1 = w.chars.length
      · rw [ite_eq_left h2] at h ⊢
        cases h
        rw [forget_deliver]
      · rw [ite_eq_right h2] at h ⊢
        cases h
        rfl
    · rw [ite_eq_right h1] at h
      cases h

private theorem sim_number {p : Bool} {b : Nat} {fs : List Frame} {r : Option Value} {n : Num} {c : Char}
    {st' : State} (h : stepNumber ⟨b, fs, r, .number n⟩ n c = some st') :
    rNumber (fs.map forgetF) n.phase c = some (forget p st') := by
  unfold stepNumber at h
  unfold rNumber
  by_cases h1 : isNumberChar c = true
  · rw [ite_eq_left h1] at h ⊢
    obtain ⟨n', hn, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← phStep_eq, hn]
    rfl
  rw [ite_eq_right h1] at h ⊢
  cases hv : n.value? with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv, Option.bind_some] at h
    have hc : canEnd n.phase = true := by
      unfold Num.value? at hv
      split at hv
      · assumption
      · cases hv
    rw [ite_eq_left hc, ← frames_deliver ⟨b, fs, r, .value⟩ v]
    exact sim_after (mode_deliver _ _) h

/-- What the scanner's escape gives the recognizer's: the same with `pairs`; without, a surrogate's escape as any
other. -/
private theorem sim_esc {p : Bool} {held held' : String} {e e' : Escape} {c : Char}
    (h : strChar held e c = some (held', e')) : escStep p (forgetE p e) c = some (forgetE p e') := by
  cases p with
  | true =>
    simp only [escStep, forgetE]
    rw [strChar_snd "" held, h]
    rfl
  | false =>
    simp only [escStep]
    cases e with
    | none =>
      simp only [strChar] at h
      by_cases h1 : c = '\\'
      · rw [ite_eq_left h1] at h
        cases h
        simp [forgetE, looseStep, h1]
      rw [ite_eq_right h1] at h
      by_cases h2 : c.toNat < 0x20
      · rw [ite_eq_left h2] at h
        cases h
      rw [ite_eq_right h2] at h
      cases h
      simp [forgetE, looseStep, h1, h2]
    | backslash =>
      simp only [strChar] at h
      by_cases h1 : c = 'u'
      · rw [ite_eq_left h1] at h
        cases h
        simp [forgetE, looseStep, h1]
      rw [ite_eq_right h1] at h
      obtain ⟨d, hd, hh⟩ := Option.map_eq_some_iff.mp h
      cases hh
      simp [forgetE, looseStep, h1, hd]
    | unicode n code =>
      simp only [strChar] at h
      cases hx : hexValue? c with
      | none => rw [hx] at h; cases h
      | some x =>
        rw [hx] at h
        simp only at h
        by_cases h1 : n = 1 ∧ 0xDC ≤ code * 16 + x ∧ code * 16 + x ≤ 0xDF
        · rw [ite_eq_left h1] at h
          cases h
        rw [ite_eq_right h1] at h
        by_cases h2 : n < 3
        · rw [ite_eq_left h2] at h
          cases h
          simp [forgetE, looseStep, hx, h2]
        rw [ite_eq_right h2] at h
        by_cases h3 : 0xD800 ≤ code * 16 + x ∧ code * 16 + x < 0xDC00
        · rw [ite_eq_left h3] at h
          cases h
          simp [forgetE, looseStep, hx, h2]
        rw [ite_eq_right h3] at h
        cases h
        simp [forgetE, looseStep, hx, h2]
    | high hi =>
      simp only [strChar] at h
      by_cases h1 : c = '\\'
      · rw [ite_eq_left h1] at h
        cases h
        simp [forgetE, looseStep, h1]
      rw [ite_eq_right h1] at h
      cases h
    | highBackslash hi =>
      simp only [strChar] at h
      by_cases h1 : c = 'u'
      · rw [ite_eq_left h1] at h
        cases h
        simp [forgetE, looseStep, h1]
      rw [ite_eq_right h1] at h
      cases h
    | low hi n code =>
      simp only [strChar] at h
      cases hx : hexValue? c with
      | none => rw [hx] at h; cases h
      | some x =>
        rw [hx] at h
        simp only at h
        by_cases h0 : n = 0
        · subst h0
          rw [ite_eq_left rfl] at h
          by_cases h1 : code * 16 + x = 0xD
          · rw [ite_eq_left h1] at h
            cases h
            simp [forgetE, looseStep, hx]
          rw [ite_eq_right h1] at h
          cases h
        rw [ite_eq_right h0] at h
        by_cases h1 : n = 1
        · subst h1
          rw [ite_eq_left rfl] at h
          by_cases h2 : 0xDC ≤ code * 16 + x ∧ code * 16 + x ≤ 0xDF
          · rw [ite_eq_left h2] at h
            cases h
            simp [forgetE, looseStep, hx]
          rw [ite_eq_right h2] at h
          cases h
        rw [ite_eq_right h1] at h
        by_cases h2 : n = 2
        · subst h2
          rw [ite_eq_left rfl] at h
          cases h
          simp [forgetE, looseStep, hx]
        rw [ite_eq_right h2] at h
        cases h
        have h3 : ¬n < 3 := by omega
        simp [forgetE, looseStep, hx, h3]

/-- A quote that the scanner's escape lets a string go on with: the recognizer's escape does not end the string with
it either. -/
private theorem quote_of_esc {p : Bool} {held held' : String} {e e' : Escape} {c : Char}
    (hq : e = .none → c ≠ '"') (h : strChar held e c = some (held', e')) : forgetE p e = .none → c ≠ '"' := by
  intro he
  cases p with
  | true => exact hq he
  | false =>
    cases e with
    | none => exact hq rfl
    | high hi =>
      simp only [strChar] at h
      by_cases h1 : c = '\\'
      · rw [h1]
        decide
      · rw [ite_eq_right h1] at h
        cases h
    | _ => cases he

private theorem rString_of_esc {p : Bool} {fs : List RF} {key : Bool} {e e' : Escape} {c : Char}
    (hq : e = .none → c ≠ '"') (h : escStep p e c = some e') : rString p fs key e c = some ⟨fs, .string key e'⟩ := by
  cases e with
  | none => simp [rString, hq rfl, h]
  | _ => simp [rString, h]

private theorem stepString_eq {st : State} {key : Bool} {held : String} {e : Escape} {c : Char}
    (hq : e = .none → c ≠ '"') : stepString st key held e c = strStep st key held e c := by
  cases e with
  | none => simp [stepString, hq rfl]
  | _ => rfl

private theorem sim_string {p : Bool} {b : Nat} {fs : List Frame} {r : Option Value} {key : Bool} {held : String}
    {e : Escape} {c : Char} {st' : State} (h : stepString ⟨b, fs, r, .string key held e⟩ key held e c = some st') :
    rString p (fs.map forgetF) key (forgetE p e) c = some (forget p st') := by
  by_cases hq : e = .none ∧ c = '"'
  · obtain ⟨rfl, rfl⟩ := hq
    simp only [stepString, ite_true, closeString] at h
    cases key with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst h
      rw [forget_deliver]
      simp [rString]
    | true =>
      simp only [ite_true, closeKey] at h
      cases fs with
      | nil => cases h
      | cons f fs =>
        cases f with
        | array items => cases h
        | table ms keys k =>
          obtain ⟨keys', -, rfl⟩ := Option.map_eq_some_iff.mp h
          simp [rString, forget, forgetM, forgetF]
  · have hq' : e = .none → c ≠ '"' := fun he hc => hq ⟨he, hc⟩
    rw [stepString_eq hq'] at h
    obtain ⟨⟨held', e'⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rString_of_esc (quote_of_esc hq' hs) (sim_esc hs)

/-- Where the scanner steps, the recognizer steps, to what it forgets. -/
private theorem sim_step {p : Bool} {st st' : State} {c : Char} (h : step st c = some st') :
    rStep p (forget p st) c = some (forget p st') := by
  rcases st with ⟨b, fs, r, m⟩
  cases m with
  | value => exact sim_value h
  | key => exact sim_key h
  | colon => exact sim_colon h
  | after => exact sim_after rfl h
  | literal w k => exact sim_literal h
  | number n => exact sim_number h
  | string key held e => exact sim_string h

private theorem rRun_nil (p : Bool) (s : RS) : rRun p s [] = some s := rfl

private theorem rRun_cons (p : Bool) (s : RS) (c : Char) (cs : List Char) :
    rRun p s (c :: cs) = (rStep p s c).bind (rRun p · cs) := by
  simp [rRun, List.foldlM_cons]

private theorem rRun_append (p : Bool) (s : RS) (xs ys : List Char) :
    rRun p s (xs ++ ys) = (rRun p s xs).bind (rRun p · ys) := by
  simp [rRun, List.foldlM_append]

/-- Where the scanner's run goes, the recognizer's goes, to what it forgets. -/
private theorem sim_run {p : Bool} : ∀ {cs : List Char} {st st' : State}, run st cs = some st' →
    rRun p (forget p st) cs = some (forget p st')
  | [], st, st', h => by
    cases h
    rfl
  | c :: cs, st, st', h => by
    rw [run_cons] at h
    cases hs : step st c with
    | none => rw [hs] at h; cases h
    | some st₁ =>
      rw [hs, Option.bind_some] at h
      rw [rRun_cons, sim_step hs, Option.bind_some]
      exact sim_run h

/-! What the scanner refuses by RFC 8259's grammar, the recognizer refuses; and what it refuses as a surrogate, the
recognizer refuses when it tells whether surrogates pair. -/

private theorem refuse_value {b : Nat} {fs : List Frame} {r : Option Value} {c : Char}
    (hs : stepValue ⟨b, fs, r, .value⟩ c = none) (hw : ¬((c = '[' ∨ c = '{') ∧ b = 0)) :
    rValue (fs.map forgetF) c = none := by
  unfold stepValue at hs
  unfold rValue
  by_cases hg : gap c = true
  · rw [ite_eq_left hg] at hs
    cases hs
  rw [ite_eq_right hg] at hs ⊢
  by_cases h1 : c = ']'
  · rw [ite_eq_left h1] at hs ⊢
    cases fs with
    | nil => rfl
    | cons f fs =>
      cases f with
      | array items =>
        cases items with
        | nil => simp [closeArray] at hs
        | cons x xs => rfl
      | table ms keys key => rfl
  rw [ite_eq_right h1] at hs ⊢
  unfold startValue at hs
  by_cases h2 : c = 'n'
  · rw [ite_eq_left h2] at hs
    cases hs
  rw [ite_eq_right h2] at hs ⊢
  by_cases h3 : c = 't'
  · rw [ite_eq_left h3] at hs
    cases hs
  rw [ite_eq_right h3] at hs ⊢
  by_cases h4 : c = 'f'
  · rw [ite_eq_left h4] at hs
    cases hs
  rw [ite_eq_right h4] at hs ⊢
  by_cases h5 : c = '"'
  · rw [ite_eq_left h5] at hs
    cases hs
  rw [ite_eq_right h5] at hs ⊢
  by_cases h6 : c = '['
  · rw [ite_eq_left h6] at hs
    unfold openFrame at hs
    split at hs
    · cases hs
    · rename_i hb
      exact absurd ⟨Or.inl h6, by simp only at hb; omega⟩ hw
  rw [ite_eq_right h6] at hs ⊢
  by_cases h7 : c = '{'
  · rw [ite_eq_left h7] at hs
    unfold openFrame at hs
    split at hs
    · cases hs
    · rename_i hb
      exact absurd ⟨Or.inr h7, by simp only at hb; omega⟩ hw
  rw [ite_eq_right h7] at hs ⊢
  rw [← phStart_eq, Option.map_eq_none_iff.mp hs]
  rfl

private theorem refuse_key {b : Nat} {fs : List Frame} {r : Option Value} {c : Char}
    (hs : stepKey ⟨b, fs, r, .key⟩ c = none) : rKey (fs.map forgetF) c = none := by
  unfold stepKey at hs
  unfold rKey
  by_cases hg : gap c = true
  · rw [ite_eq_left hg] at hs
    cases hs
  rw [ite_eq_right hg] at hs ⊢
  by_cases h1 : c = '"'
  · rw [ite_eq_left h1] at hs
    cases hs
  rw [ite_eq_right h1] at hs ⊢
  by_cases h2 : c = '}'
  · rw [ite_eq_left h2] at hs ⊢
    cases fs with
    | nil => rfl
    | cons f fs =>
      cases f with
      | array items => rfl
      | table ms keys key =>
        cases ms with
        | nil => simp [closeTable] at hs
        | cons x xs => rfl
  rw [ite_eq_right h2]

private theorem refuse_colon {b : Nat} {fs : List Frame} {r : Option Value} {c : Char}
    (hs : stepColon ⟨b, fs, r, .colon⟩ c = none) : rColon (fs.map forgetF) c = none := by
  unfold stepColon at hs
  unfold rColon
  by_cases hg : gap c = true
  · rw [ite_eq_left hg] at hs
    cases hs
  rw [ite_eq_right hg] at hs ⊢
  by_cases h1 : c = ':'
  · rw [ite_eq_left h1] at hs
    cases hs
  rw [ite_eq_right h1]

private theorem refuse_after {st : State} {c : Char} (hs : stepAfter st c = none) :
    rAfter (st.frames.map forgetF) c = none := by
  rcases st with ⟨b, fs, r, m⟩
  unfold stepAfter at hs
  unfold rAfter
  by_cases hg : gap c = true
  · rw [ite_eq_left hg] at hs
    cases hs
  rw [ite_eq_right hg] at hs ⊢
  cases fs with
  | nil => rfl
  | cons f fs =>
    cases f with
    | array items =>
      simp only [List.map_cons, forgetF] at hs ⊢
      by_cases h1 : c = ','
      · rw [ite_eq_left h1] at hs
        cases hs
      rw [ite_eq_right h1] at hs ⊢
      by_cases h2 : c = ']'
      · rw [ite_eq_left h2] at hs
        simp [closeArray] at hs
      rw [ite_eq_right h2]
    | table ms keys key =>
      simp only [List.map_cons, forgetF] at hs ⊢
      by_cases h1 : c = ','
      · rw [ite_eq_left h1] at hs
        cases hs
      rw [ite_eq_right h1] at hs ⊢
      by_cases h2 : c = '}'
      · rw [ite_eq_left h2] at hs
        simp [closeTable] at hs
      rw [ite_eq_right h2]

private theorem refuse_literal {b : Nat} {fs : List Frame} {r : Option Value} {w : Word} {k : Nat} {c : Char}
    (hs : stepLiteral ⟨b, fs, r, .literal w k⟩ w k c = none) : rLiteral (fs.map forgetF) w k c = none := by
  unfold stepLiteral at hs
  unfold rLiteral
  cases hk : w.chars[k]? with
  | none => rfl
  | some x =>
    simp only [hk] at hs ⊢
    by_cases h1 : c = x
    · rw [ite_eq_left h1] at hs
      by_cases h2 : k + 1 = w.chars.length
      · rw [ite_eq_left h2] at hs
        cases hs
      · rw [ite_eq_right h2] at hs
        cases hs
    · rw [ite_eq_right h1]

private theorem value?_eq (n : Num) : n.value? = if canEnd n.phase then some n.value else none := rfl

private theorem refuse_number {b : Nat} {fs : List Frame} {r : Option Value} {n : Num} {c : Char}
    (hs : stepNumber ⟨b, fs, r, .number n⟩ n c = none) : rNumber (fs.map forgetF) n.phase c = none := by
  unfold stepNumber at hs
  unfold rNumber
  by_cases h1 : isNumberChar c = true
  · rw [ite_eq_left h1] at hs ⊢
    rw [← phStep_eq, Option.map_eq_none_iff.mp hs]
    rfl
  rw [ite_eq_right h1] at hs ⊢
  rw [value?_eq] at hs
  by_cases hc : canEnd n.phase = true
  · rw [ite_eq_left hc, Option.bind_some] at hs
    rw [ite_eq_left hc, ← frames_deliver ⟨b, fs, r, .value⟩ n.value]
    exact refuse_after hs
  · rw [ite_eq_right hc]

private theorem refuse_string_grammar {b : Nat} {fs : List Frame} {r : Option Value} {key : Bool} {held : String}
    {e : Escape} {c : Char} (hs : stepString ⟨b, fs, r, .string key held e⟩ key held e c = none)
    (hw : refusal ⟨b, fs, r, .string key held e⟩ c = .grammar) :
    rString false (fs.map forgetF) key (forgetE false e) c = none := by
  cases e with
  | none =>
    simp only [refusal] at hw
    have hw' : ¬(key = true ∧ c = '"') := fun h => by rw [ite_eq_left h] at hw; cases hw
    by_cases hq : c = '"'
    · subst hq
      cases key with
      | false => simp [stepString, closeString] at hs
      | true => exact absurd ⟨rfl, rfl⟩ hw'
    rw [stepString_eq (fun _ => hq)] at hs
    simp only [strStep, Option.map_eq_none_iff, strChar] at hs
    have h1 : c ≠ '\\' := fun h => by rw [ite_eq_left h] at hs; cases hs
    rw [ite_eq_right h1] at hs
    have h2 : c.toNat < 0x20 := Decidable.byContradiction fun h => by rw [ite_eq_right h] at hs; cases hs
    simp [rString, hq, escStep, looseStep, h1, h2]
  | backslash =>
    simp only [stepString, strStep, Option.map_eq_none_iff, strChar] at hs
    have h1 : c ≠ 'u' := fun h => by rw [ite_eq_left h] at hs; cases hs
    rw [ite_eq_right h1, Option.map_eq_none_iff] at hs
    simp [rString, escStep, looseStep, h1, hs]
  | unicode n code =>
    simp only [refusal] at hw
    simp only [stepString, strStep, Option.map_eq_none_iff, strChar] at hs
    cases hx : hexValue? c with
    | none => simp [rString, escStep, looseStep, hx]
    | some x =>
      rw [hx] at hs hw
      simp only at hs
      by_cases h1 : n = 1 ∧ 0xDC ≤ code * 16 + x ∧ code * 16 + x ≤ 0xDF
      · rw [ite_eq_left (by simpa using h1)] at hw
        cases hw
      · rw [ite_eq_right h1] at hs
        by_cases h2 : n < 3
        · rw [ite_eq_left h2] at hs
          cases hs
        · rw [ite_eq_right h2] at hs
          split at hs <;> cases hs
  | high hi =>
    simp only [refusal] at hw
    have h1 : c.toNat < 0x20 := Decidable.byContradiction fun h => by
      rw [ite_eq_left (Nat.le_of_not_lt h)] at hw
      cases hw
    have h2 : c ≠ '"' := fun h => by subst h; simp at h1
    have h3 : c ≠ '\\' := fun h => by subst h; simp at h1
    simp [rString, forgetE, escStep, looseStep, h1, h2, h3]
  | highBackslash hi =>
    simp only [refusal] at hw
    simp only [stepString, strStep, Option.map_eq_none_iff, strChar] at hs
    have h1 : c ≠ 'u' := fun h => by rw [ite_eq_left h] at hs; cases hs
    have h2 : unescape? c = none := by
      cases hu : unescape? c with
      | none => rfl
      | some d => rw [hu] at hw; simp at hw
    simp [rString, forgetE, escStep, looseStep, h1, h2]
  | low hi n code =>
    simp only [refusal] at hw
    have h1 : hexValue? c = none := by
      cases hx : hexValue? c with
      | none => rfl
      | some x => rw [hx] at hw; simp at hw
    simp [rString, forgetE, escStep, looseStep, h1]

private theorem refuse_string_surrogate {b : Nat} {fs : List Frame} {r : Option Value} {key : Bool} {held : String}
    {e : Escape} {c : Char} (hs : stepString ⟨b, fs, r, .string key held e⟩ key held e c = none)
    (hw : refusal ⟨b, fs, r, .string key held e⟩ c = .surrogate) :
    rString true (fs.map forgetF) key (forgetE true e) c = none := by
  have viaEsc : e ≠ .none → rString true (fs.map forgetF) key (forgetE true e) c = none := by
    intro he
    rw [stepString_eq (fun h => absurd h he)] at hs
    simp only [strStep, Option.map_eq_none_iff] at hs
    have hx : escStep true e c = none := by
      simp only [escStep]
      rw [strChar_snd "" held, hs]
      rfl
    cases e with
    | none => exact absurd rfl he
    | _ => simp [rString, forgetE, hx]
  cases e with
  | none =>
    simp only [refusal] at hw
    split at hw <;> cases hw
  | backslash => cases hw
  | _ => exact viaEsc (by simp)

/-- What the scanner refuses by RFC 8259's grammar, the recognizer refuses. -/
private theorem refuse_grammar {st : State} {c : Char} (hs : step st c = none) (hw : refusal st c = .grammar) :
    rStep false (forget false st) c = none := by
  rcases st with ⟨b, fs, r, m⟩
  cases m with
  | value =>
    refine refuse_value hs fun h => ?_
    simp only [refusal] at hw
    rw [ite_eq_left h] at hw
    cases hw
  | key => exact refuse_key hs
  | colon => exact refuse_colon hs
  | after => exact refuse_after hs
  | literal w k => exact refuse_literal hs
  | number n => exact refuse_number hs
  | string key held e => exact refuse_string_grammar hs hw

/-- What the scanner refuses as leaving a surrogate unpaired, the recognizer refuses with `pairs`. -/
private theorem refuse_surrogate {st : State} {c : Char} (hs : step st c = none) (hw : refusal st c = .surrogate) :
    rStep true (forget true st) c = none := by
  rcases st with ⟨b, fs, r, m⟩
  cases m with
  | value =>
    simp only [refusal] at hw
    split at hw <;> cases hw
  | string key held e => exact refuse_string_surrogate hs hw
  | _ => cases hw

/-! The recognizer reads each JSON text, and with `pairs` each whose strings pair. -/

private theorem rStep_gap {p : Bool} {s : RS} {c : Char} (hc : gap c = true)
    (hm : s.mode = .value ∨ s.mode = .key ∨ s.mode = .colon ∨ s.mode = .after) : rStep p s c = some s := by
  rcases s with ⟨fs, m⟩
  simp only at hm
  rcases hm with rfl | rfl | rfl | rfl <;> simp [rStep, rValue, rKey, rColon, rAfter, hc]

private theorem rRun_gap {p : Bool} {s : RS}
    (hm : s.mode = .value ∨ s.mode = .key ∨ s.mode = .colon ∨ s.mode = .after) :
    ∀ {w : List Char}, Ws w → rRun p s w = some s
  | [], _ => rfl
  | c :: w, h => by
    rw [rRun_cons, rStep_gap ((gap_iff.mp h) c List.mem_cons_self) hm, Option.bind_some]
    exact rRun_gap hm (gap_iff.mpr fun x hx => gap_iff.mp h x (List.mem_cons_of_mem _ hx))

private theorem rStep_flush {p : Bool} {s : RS} {c : Char} (hc : isNumberChar c = false) :
    rStep p s c = (rFlush s).bind (rStep p · c) := by
  rcases s with ⟨fs, m⟩
  cases m with
  | number ph =>
    simp only [rStep, rFlush, rNumber, hc, Bool.false_eq_true, ite_false]
    cases canEnd ph <;> rfl
  | _ => rfl

private theorem rFlush_run {p : Bool} {s₁ s₂ : RS} (h : rFlush s₁ = some s₂) {c : Char} (hc : isNumberChar c = false)
    (t : List Char) : rRun p s₁ (c :: t) = rRun p s₂ (c :: t) := by
  rw [rRun_cons, rRun_cons, rStep_flush hc, h, Option.bind_some]

private theorem rFlush_sep {p : Bool} {s₁ s₂ : RS} (h : rFlush s₁ = some s₂) {a : List Char} (ha : Ws a) {c : Char}
    (hc : isNumberChar c = false) (t : List Char) : rRun p s₁ (a ++ c :: t) = rRun p s₂ (a ++ c :: t) := by
  cases a with
  | nil => exact rFlush_run h hc t
  | cons x a => exact rFlush_run h (gap_number ((gap_iff.mp ha) x List.mem_cons_self)) _

/-- A scanner's frame that the recognizer's stands for. -/
private def unforgetF : RF → Frame
  | .arr true => .array []
  | .arr false => .array [.null]
  | .obj true => .table [] {} ""
  | .obj false => .table [("", .null)] {} ""

@[simp] private theorem forgetF_unforgetF (f : RF) : forgetF (unforgetF f) = f := by
  cases f with
  | arr e => cases e <;> rfl
  | obj e => cases e <;> rfl

@[simp] private theorem forgetF_comp : forgetF ∘ unforgetF = id := funext forgetF_unforgetF

private theorem forget_unforget (fs : List RF) : (fs.map unforgetF).map forgetF = fs := by
  simp

/-- A scanner's state whose frames the recognizer's stand for. -/
private def lift (fs : List RF) (m : Mode) : State := ⟨0, fs.map unforgetF, none, m⟩

private theorem forget_lift (p : Bool) (fs : List RF) (m : Mode) : forget p (lift fs m) = ⟨fs, forgetM p m⟩ := by
  simp only [forget, lift, forget_unforget]

private theorem sim_flush {p : Bool} {st st' : State} (h : flush st = some st') :
    rFlush (forget p st) = some (forget p st') := by
  rcases st with ⟨b, fs, r, m⟩
  cases m with
  | number n =>
    simp only [flush] at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    have hc : canEnd n.phase = true := by
      rw [value?_eq] at hv
      by_cases hc : canEnd n.phase = true
      · exact hc
      · rw [ite_eq_right hc] at hv
        cases hv
    rw [forget_deliver]
    simp [forget, forgetM, rFlush, hc]
  | _ =>
    simp only [flush, Option.some.injEq] at h
    subst h
    rfl

private theorem word_rec {p : Bool} (w : Word) (fs : List RF) :
    rRun p ⟨fs, .value⟩ w.chars = some ⟨rdel fs, .after⟩ := by
  have := sim_run (p := p) (run_word (lift fs .value) rfl w)
  rwa [forget_lift, forget_deliver, lift, forget_unforget] at this

private theorem number_rec {p : Bool} {cs : List Char} {v : Value} (h : Rfc8259.Number cs v) (fs : List RF) :
    ∃ s, rRun p ⟨fs, .value⟩ cs = some s ∧ rFlush s = some ⟨rdel fs, .after⟩ := by
  obtain ⟨st₁, h₁, h₂⟩ := num_run h (st := lift fs .value) rfl
  refine ⟨forget p st₁, ?_, ?_⟩
  · have := sim_run (p := p) h₁
    rwa [forget_lift] at this
  · rw [sim_flush h₂, forget_deliver, lift, forget_unforget]

private theorem chars_rec {t held : List Char} (h : Chars t held) (fs : List RF) (key : Bool) :
    rRun true ⟨fs, .string key .none⟩ t = some ⟨fs, .string key .none⟩ := by
  have := sim_run (p := true) (chars_run h (lift fs .value) key "")
  simpa [forget, forgetM, lift, forget_unforget] using this

private theorem units_loose : ∀ {t : List Char} {us : List Nat}, Units t us → ∀ (fs : List RF) (key : Bool),
    rRun false ⟨fs, .string key .none⟩ t = some ⟨fs, .string key .none⟩
  | _, _, .nil, _, _ => rfl
  | _, _, .plain h1 h2 h3 ht, fs, key => by
    rw [rRun_cons]
    simp only [rStep, rString, escStep, looseStep, h2, h3, Nat.not_lt.mpr h1, ite_false, Option.map_some]
    exact units_loose ht fs key
  | _, _, .escape (e := e) he ht, fs, key => by
    have hu : e ≠ 'u' := by
      rintro rfl
      simp [unescape?] at he
    have s1 : rStep false ⟨fs, .string key .none⟩ '\\' = some ⟨fs, .string key .backslash⟩ := by
      simp [rStep, rString, escStep, looseStep]
    have s2 : rStep false ⟨fs, .string key .backslash⟩ e = some ⟨fs, .string key .none⟩ := by
      simp [rStep, rString, escStep, looseStep, hu, he]
    rw [rRun_cons, s1, Option.bind_some, rRun_cons, s2, Option.bind_some]
    exact units_loose ht fs key
  | _, _, .unicode hx ht, fs, key => by
    obtain ⟨ha, hb, hc, hd, hha, hhb, hhc, hhd, -⟩ := hex4_some hx
    simp [rRun_cons, rStep, rString, escStep, looseStep, hha, hhb, hhc, hhd]
    exact units_loose ht fs key

/-- The recognizer reads the units of a string, when they pair if it tells whether they do. -/
private theorem units_rec {p : Bool} {t : List Char} {us : List Nat} (h : Units t us)
    (hp : p = true → (decodeUtf16 us).isSome) (fs : List RF) (key : Bool) :
    rRun p ⟨fs, .string key .none⟩ t = some ⟨fs, .string key .none⟩ := by
  cases p with
  | false => exact units_loose h fs key
  | true =>
    obtain ⟨held, hd⟩ := Option.isSome_iff_exists.mp (hp rfl)
    exact chars_rec (Rfc8259.chars_of_units h hd) fs key

private theorem quoted_value {p : Bool} {k : List Char} {us : List Nat} (h : Quoted k us)
    (hp : p = true → (decodeUtf16 us).isSome) (fs : List RF) : rRun p ⟨fs, .value⟩ k = some ⟨rdel fs, .after⟩ := by
  obtain ⟨t, rfl, ht⟩ := h
  rw [List.cons_append, rRun_cons]
  have s1 : rStep p ⟨fs, .value⟩ '"' = some ⟨fs, .string false .none⟩ := by simp [rStep, rValue]
  rw [s1, Option.bind_some, rRun_append, units_rec ht hp fs false, Option.bind_some]
  simp [rRun_cons, rRun_nil, rStep, rString]

private theorem quoted_key {p : Bool} {k : List Char} {us : List Nat} (h : Quoted k us)
    (hp : p = true → (decodeUtf16 us).isSome) (fs : List RF) : rRun p ⟨fs, .key⟩ k = some ⟨fs, .colon⟩ := by
  obtain ⟨t, rfl, ht⟩ := h
  rw [List.cons_append, rRun_cons]
  have s1 : rStep p ⟨fs, .key⟩ '"' = some ⟨fs, .string true .none⟩ := by simp [rStep, rKey]
  rw [s1, Option.bind_some, rRun_append, units_rec ht hp fs true, Option.bind_some]
  simp [rRun_cons, rRun_nil, rStep, rString]

private theorem paired_string {us : List Nat} (h : Paired (.string us)) : (decodeUtf16 us).isSome := by
  cases h
  assumption

private theorem paired_array {xs : List Tree} (h : Paired (.array xs)) : PairedItems xs := by
  cases h
  assumption

private theorem paired_object {fs : List (List Nat × Tree)} (h : Paired (.object fs)) : PairedFields fs := by
  cases h
  assumption

private theorem pairedItems_cons {x : Tree} {xs : List Tree} (h : PairedItems (x :: xs)) :
    Paired x ∧ PairedItems xs := by
  cases h
  exact ⟨‹_›, ‹_›⟩

private theorem pairedFields_cons {us : List Nat} {x : Tree} {fs : List (List Nat × Tree)}
    (h : PairedFields ((us, x) :: fs)) : (decodeUtf16 us).isSome ∧ Paired x ∧ PairedFields fs := by
  cases h
  exact ⟨‹_›, ‹_›, ‹_›⟩

private theorem open_arr (p : Bool) (fs : List RF) : rStep p ⟨fs, .value⟩ '[' = some ⟨.arr true :: fs, .value⟩ := by
  simp [rStep, rValue]

private theorem open_obj (p : Bool) (fs : List RF) : rStep p ⟨fs, .value⟩ '{' = some ⟨.obj true :: fs, .key⟩ := by
  simp [rStep, rValue]

mutual

/-- The recognizer reads a value, whose strings pair if it tells whether they do, and ends it once what follows is not a
number's. -/
private theorem node_rec {p : Bool} : ∀ {cs : List Char} {t : Tree}, Node cs t → (p = true → Paired t) →
    ∀ fs : List RF, ∃ s, rRun p ⟨fs, .value⟩ cs = some s ∧ rFlush s = some ⟨rdel fs, .after⟩
  | _, _, .null, _, fs => ⟨_, word_rec .null fs, rfl⟩
  | _, _, .true, _, fs => ⟨_, word_rec .true fs, rfl⟩
  | _, _, .false, _, fs => ⟨_, word_rec .false fs, rfl⟩
  | _, _, .number h, _, fs => number_rec h fs
  | _, _, .string h, hp, fs => ⟨_, quoted_value h (fun e => paired_string (hp e)) fs, rfl⟩
  | _, _, .emptyArray hw, _, fs => by
    refine ⟨⟨rdel fs, .after⟩, ?_, rfl⟩
    rw [List.cons_append, rRun_cons, open_arr, Option.bind_some, rRun_append, rRun_gap (Or.inl rfl) hw,
      Option.bind_some]
    simp [rRun_cons, rRun_nil, rStep, rValue]
  | _, _, .array (a := a) (cs := cs) (b := b) ha hi hb, hp, fs => by
    obtain ⟨s₁, h₁, h₂⟩ := items_rec hi (fun e => paired_array (hp e)) true fs
    refine ⟨⟨rdel fs, .after⟩, ?_, rfl⟩
    rw [show ('[' :: a ++ cs ++ b ++ [']'] : List Char) = '[' :: (a ++ (cs ++ (b ++ [']']))) by simp, rRun_cons,
      open_arr, Option.bind_some, rRun_append, rRun_gap (Or.inl rfl) ha, Option.bind_some, rRun_append, h₁,
      Option.bind_some, rFlush_sep h₂ hb (c := ']') rfl [], rRun_append,
      rRun_gap (Or.inr (Or.inr (Or.inr rfl))) hb, Option.bind_some]
    simp [rRun_cons, rRun_nil, rStep, rAfter]
  | _, _, .emptyObject hw, _, fs => by
    refine ⟨⟨rdel fs, .after⟩, ?_, rfl⟩
    rw [List.cons_append, rRun_cons, open_obj, Option.bind_some, rRun_append, rRun_gap (Or.inr (Or.inl rfl)) hw,
      Option.bind_some]
    simp [rRun_cons, rRun_nil, rStep, rKey]
  | _, _, .object (a := a) (cs := cs) (b := b) ha hf hb, hp, fs => by
    obtain ⟨s₁, h₁, h₂⟩ := fields_rec hf (fun e => paired_object (hp e)) true fs
    refine ⟨⟨rdel fs, .after⟩, ?_, rfl⟩
    rw [show ('{' :: a ++ cs ++ b ++ ['}'] : List Char) = '{' :: (a ++ (cs ++ (b ++ ['}']))) by simp, rRun_cons,
      open_obj, Option.bind_some, rRun_append, rRun_gap (Or.inr (Or.inl rfl)) ha, Option.bind_some, rRun_append, h₁,
      Option.bind_some, rFlush_sep h₂ hb (c := '}') rfl [], rRun_append,
      rRun_gap (Or.inr (Or.inr (Or.inr rfl))) hb, Option.bind_some]
    simp [rRun_cons, rRun_nil, rStep, rAfter]

private theorem items_rec {p : Bool} : ∀ {cs : List Char} {xs : List Tree}, Items cs xs →
    (p = true → PairedItems xs) → ∀ (em : Bool) (fs : List RF),
    ∃ s, rRun p ⟨.arr em :: fs, .value⟩ cs = some s ∧ rFlush s = some ⟨.arr false :: fs, .after⟩
  | _, _, .last hn, hp, em, fs => node_rec hn (fun e => (pairedItems_cons (hp e)).1) (.arr em :: fs)
  | _, _, .cons (cs := cs) (a := a) (b := b) (rest := rest) hn ha hb hr, hp, em, fs => by
    obtain ⟨s₁, h₁, h₂⟩ := node_rec hn (fun e => (pairedItems_cons (hp e)).1) (.arr em :: fs)
    replace h₂ : rFlush s₁ = some ⟨.arr false :: fs, .after⟩ := h₂
    have hc : rStep p ⟨.arr false :: fs, .after⟩ ',' = some ⟨.arr false :: fs, .value⟩ := by simp [rStep, rAfter]
    rw [show (cs ++ a ++ ',' :: b ++ rest : List Char) = cs ++ (a ++ ',' :: (b ++ rest)) by simp, rRun_append, h₁,
      Option.bind_some, rFlush_sep h₂ ha (c := ',') rfl, rRun_append, rRun_gap (Or.inr (Or.inr (Or.inr rfl))) ha,
      Option.bind_some, rRun_cons, hc, Option.bind_some, rRun_append, rRun_gap (Or.inl rfl) hb, Option.bind_some]
    exact items_rec hr (fun e => (pairedItems_cons (hp e)).2) false fs

private theorem fields_rec {p : Bool} : ∀ {cs : List Char} {ms : List (List Nat × Tree)}, Fields cs ms →
    (p = true → PairedFields ms) → ∀ (em : Bool) (fs : List RF),
    ∃ s, rRun p ⟨.obj em :: fs, .key⟩ cs = some s ∧ rFlush s = some ⟨.obj false :: fs, .after⟩
  | _, _, .last (k := k) (a := a) (b := b) (cs := cs) hk ha hb hn, hp, em, fs => by
    obtain ⟨s₁, h₁, h₂⟩ := node_rec hn (fun e => (pairedFields_cons (hp e)).2.1) (.obj em :: fs)
    refine ⟨s₁, ?_, h₂⟩
    have hc : rStep p ⟨.obj em :: fs, .colon⟩ ':' = some ⟨.obj em :: fs, .value⟩ := by simp [rStep, rColon]
    rw [show (k ++ a ++ ':' :: b ++ cs : List Char) = k ++ (a ++ ':' :: (b ++ cs)) by simp, rRun_append,
      quoted_key hk (fun e => (pairedFields_cons (hp e)).1) _, Option.bind_some, rRun_append,
      rRun_gap (Or.inr (Or.inr (Or.inl rfl))) ha, Option.bind_some, rRun_cons, hc, Option.bind_some, rRun_append,
      rRun_gap (Or.inl rfl) hb, Option.bind_some]
    exact h₁
  | _, _, .cons (k := k) (a := a) (b := b) (cs := cs) (c := c) (d := d) (rest := rest) hk ha hb hn hc hd hr, hp, em,
      fs => by
    obtain ⟨s₁, h₁, h₂⟩ := node_rec hn (fun e => (pairedFields_cons (hp e)).2.1) (.obj em :: fs)
    replace h₂ : rFlush s₁ = some ⟨.obj false :: fs, .after⟩ := h₂
    have hcol : rStep p ⟨.obj em :: fs, .colon⟩ ':' = some ⟨.obj em :: fs, .value⟩ := by simp [rStep, rColon]
    have hcom : rStep p ⟨.obj false :: fs, .after⟩ ',' = some ⟨.obj false :: fs, .key⟩ := by simp [rStep, rAfter]
    rw [show (k ++ a ++ ':' :: b ++ cs ++ c ++ ',' :: d ++ rest : List Char) =
      k ++ (a ++ ':' :: (b ++ (cs ++ (c ++ ',' :: (d ++ rest))))) by simp, rRun_append,
      quoted_key hk (fun e => (pairedFields_cons (hp e)).1) _, Option.bind_some, rRun_append,
      rRun_gap (Or.inr (Or.inr (Or.inl rfl))) ha, Option.bind_some, rRun_cons, hcol, Option.bind_some, rRun_append,
      rRun_gap (Or.inl rfl) hb, Option.bind_some, rRun_append, h₁, Option.bind_some, rFlush_sep h₂ hc (c := ',') rfl,
      rRun_append, rRun_gap (Or.inr (Or.inr (Or.inr rfl))) hc, Option.bind_some, rRun_cons, hcom, Option.bind_some,
      rRun_append, rRun_gap (Or.inr (Or.inl rfl)) hd, Option.bind_some]
    exact fields_rec hr (fun e => (pairedFields_cons (hp e)).2.2) false fs

end

/-- The recognizer reads each JSON text, and with `pairs` each whose strings pair. -/
private theorem plain_rec {p : Bool} {cs : List Char} {t : Tree} (h : Plain cs t) (hp : p = true → Paired t) :
    (rRun p ⟨[], .value⟩ cs).isSome := by
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := h
  obtain ⟨s₁, h₁, h₂⟩ := node_rec hb hp []
  rw [rRun_append, rRun_append, rRun_gap (Or.inl rfl) ha, Option.bind_some, h₁, Option.bind_some]
  cases c with
  | nil => rfl
  | cons x c' =>
    rw [rFlush_run h₂ (gap_number ((gap_iff.mp hc) x List.mem_cons_self)),
      rRun_gap (Or.inr (Or.inr (Or.inr rfl))) hc]
    rfl

/-- Where the recognizer refuses a character after what the scanner read, no JSON text goes on with it, or none whose
strings pair. -/
private theorem no_text {p : Bool} {d : Nat} {cs : List Char} {st : State} {c : Char}
    (hr : run (start d) cs = some st) (hs : rStep p (forget p st) c = none) {rest : List Char} {t : Tree}
    (h : Plain (cs ++ c :: rest) t) (hp : p = true → Paired t) : False := by
  have h1 := plain_rec h hp
  have h2 : rRun p ⟨[], .value⟩ cs = some (forget p st) := sim_run hr
  rw [rRun_append, h2, Option.bind_some, rRun_cons, hs] at h1
  cases h1

/-- A character past ASCII that the scanner refuses where `refusalRange` gives RFC 8259's grammar, `refusal` gives the
grammar for. -/
private theorem refusal_wide {st : State} {c : Char} (hc : 0x80 ≤ c.toNat) (hw : refusalRange st = .grammar) :
    refusal st c = .grammar := by
  rcases st with ⟨b, fs, r, m⟩
  have h1 : c ≠ '[' := ne_wide hc (by decide)
  have h2 : c ≠ '{' := ne_wide hc (by decide)
  have h3 : c ≠ '"' := ne_wide hc (by decide)
  cases m with
  | value => simp [refusal, h1, h2]
  | string key held e =>
    cases e with
    | none => simp [refusal, h3]
    | backslash => rfl
    | unicode n code => simp [refusal, hexValue_wide hc]
    | high hi => cases hw
    | highBackslash hi => simp [refusal, unescape_wide hc]
    | low hi n code => simp [refusal, hexValue_wide hc]
  | _ => rfl

/-- A character that the scanner refuses by RFC 8259's grammar begins no JSON text after the characters before it. -/
theorem refusal_grammar {d : Nat} {cs : List Char} {st : State} {c : Char} (hr : run (start d) cs = some st)
    (hs : step st c = none) (hw : refusal st c = .grammar) : ¬ ∃ rest t, Plain (cs ++ c :: rest) t := by
  rintro ⟨rest, t, h⟩
  exact no_text hr (refuse_grammar hs hw) h nofun

/-- A character that the scanner refuses as leaving a surrogate unpaired begins no JSON text whose strings pair after
the characters before it. -/
theorem refusal_unpaired {d : Nat} {cs : List Char} {st : State} {c : Char} (hr : run (start d) cs = some st)
    (hs : step st c = none) (hw : refusal st c = .surrogate) : ¬ ∃ rest t, Plain (cs ++ c :: rest) t ∧ Paired t := by
  rintro ⟨rest, t, h, hp⟩
  exact no_text hr (refuse_surrogate hs hw) h fun _ => hp

/-- When the scanner refuses each character past ASCII from `lo` to `hi` by RFC 8259's grammar, each begins no JSON
text after the characters before it. -/
theorem refusalRange_grammar {d : Nat} {cs : List Char} {st : State} {lo hi : Nat} (hr : run (start d) cs = some st)
    (hs : stepRange st lo hi = false) (hw : refusalRange st = .grammar) {c : Char} (hlo : 0x80 ≤ lo)
    (hc : lo ≤ c.toNat ∧ c.toNat ≤ hi) : ¬ ∃ rest t, Plain (cs ++ c :: rest) t := by
  have hs' : step st c = none := by
    cases h : step st c with
    | none => rfl
    | some st' =>
      have := (stepRange_iff st hlo).mpr ⟨c, hc.1, hc.2, by rw [h]; rfl⟩
      rw [hs] at this
      cases this
  exact refusal_grammar hr hs' (refusal_wide (by omega) hw)

/-- When the scanner refuses the characters past ASCII as leaving a surrogate unpaired, each begins no JSON text whose
strings pair after the characters before it. -/
theorem refusalRange_unpaired {d : Nat} {cs : List Char} {st : State} (hr : run (start d) cs = some st)
    (hw : refusalRange st = .surrogate) {c : Char} (h80 : 0x80 ≤ c.toNat) :
    ¬ ∃ rest t, Plain (cs ++ c :: rest) t ∧ Paired t := by
  rcases st with ⟨b, fs, r, m⟩
  cases m with
  | string key held e =>
    cases e with
    | high hi =>
      have h1 : c ≠ '\\' := ne_wide h80 (by decide)
      refine refusal_unpaired hr ?_ ?_
      · simp [step, stepString, strStep, strChar, h1]
      · simp only [refusal]
        rw [ite_eq_left (by omega)]
    | _ => cases hw
  | _ => cases hw

end Scan

end ExactJSON
