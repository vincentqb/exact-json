module

public import ExactJSON.Solution.Scanner
public import ExactJSON.Grammar
public import ExactJSON.ValueLaws

public section

namespace ExactJSON

namespace Scan

open Rfc8259 (Ws Digits Whole Fraction Exponent Chars Str Number Val Elements Pairs Strict hexValue? hex4? unescape?
  digitsValue numberOf)

@[simp] theorem run_nil (st : State) : run st [] = some st := rfl

theorem run_cons (st : State) (c : Char) (cs : List Char) : run st (c :: cs) = (step st c).bind (run · cs) := by
  simp [run, List.foldlM_cons]

theorem run_append (st : State) (xs ys : List Char) : run st (xs ++ ys) = (run st xs).bind (run · ys) := by
  simp [run, List.foldlM_append]

@[simp] private theorem deliver_mode (st : State) (m : Mode) (v : Value) :
    deliver { st with mode := m } v = deliver st v := by
  rcases st with ⟨b, fs, r, m'⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

@[simp] private theorem budget_deliver (st : State) (v : Value) : (deliver st v).budget = st.budget := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

@[simp] theorem mode_deliver (st : State) (v : Value) : (deliver st v).mode = .after := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

@[simp] private theorem length_deliver (st : State) (v : Value) : (deliver st v).frames.length = st.frames.length := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

private theorem gap_ws {c : Char} : gap c = true ↔ c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r' := by
  simp [gap, or_assoc]

@[simp] theorem gap_eq_false {c : Char} (h : (c == ' ' || c == '\t' || c == '\n' || c == '\r') = false) :
    gap c = false := h

theorem gap_iff {w : List Char} : Ws w ↔ ∀ c ∈ w, gap c = true := by
  simp only [Ws, gap_ws]

theorem gap_nil : Ws [] := gap_iff.mpr (by simp)

private theorem gap_append {a b : List Char} (ha : Ws a) (hb : Ws b) : Ws (a ++ b) :=
  gap_iff.mpr fun c hc => (List.mem_append.mp hc).elim (gap_iff.mp ha c) (gap_iff.mp hb c)

private theorem gap_snoc {a : List Char} (ha : Ws a) {c : Char} (hc : gap c = true) : Ws (a ++ [c]) :=
  gap_append ha (gap_iff.mpr (by simpa using hc))

theorem gap_number {c : Char} (h : gap c = true) : isNumberChar c = false := by
  rcases gap_ws.mp h with rfl | rfl | rfl | rfl <;> rfl

private theorem step_gap {st : State} {c : Char} (hc : gap c = true)
    (hm : st.mode = .value ∨ st.mode = .key ∨ st.mode = .colon ∨ st.mode = .after) : step st c = some st := by
  rcases hm with hm | hm | hm | hm <;> simp [step, hm, stepValue, stepKey, stepColon, stepAfter, hc]

private theorem run_gap {st : State} (hm : st.mode = .value ∨ st.mode = .key ∨ st.mode = .colon ∨ st.mode = .after) :
    ∀ {w : List Char}, Ws w → run st w = some st
  | [], _ => rfl
  | c :: w, h => by
    rw [run_cons, step_gap ((gap_iff.mp h) c List.mem_cons_self) hm]
    exact run_gap hm (gap_iff.mpr fun x hx => gap_iff.mp h x (List.mem_cons_of_mem _ hx))

private theorem step_flush {st : State} {c : Char} (hc : isNumberChar c = false) :
    step st c = (flush st).bind (step · c) := by
  cases hm : st.mode with
  | number n =>
    simp only [step, hm, flush, stepNumber, hc, Bool.false_eq_true, ite_false]
    cases n.value? <;> simp
  | _ => simp [step, hm, flush]

private theorem run_flush {st st' : State} (h : flush st = some st') {c : Char} {cs : List Char}
    (hc : isNumberChar c = false) : run st (c :: cs) = run st' (c :: cs) := by
  rw [run_cons, run_cons, step_flush hc, h]
  rfl

private theorem flush_after {st : State} (h : st.mode = .after) : flush st = some st := by
  simp [flush, h]

private theorem flush_sep {st₁ st₂ : State} (h : flush st₁ = some st₂) {a : List Char} (ha : Ws a)
    {c : Char} (hc : isNumberChar c = false) (t : List Char) : run st₁ (a ++ c :: t) = run st₂ (a ++ c :: t) := by
  cases a with
  | nil => exact run_flush h hc
  | cons x a => exact run_flush h (gap_number ((gap_iff.mp ha) x List.mem_cons_self))

theorem run_word (st : State) (hm : st.mode = .value) (w : Word) :
    run st w.chars = some (deliver st w.value) := by
  cases w <;> simp [Word.chars, run_cons, step, hm, stepValue, startValue, stepLiteral, Word.value]

@[expose] def KeyMem (keys : Std.TreeSet String compare) (ks : List String) : Prop :=
  (∀ k, keys.contains k = true ↔ k ∈ ks) ∨ (keys.isEmpty = true ∧ ks.Pairwise fun a b => b < a)

private theorem keyMem_empty : KeyMem {} [] :=
  Or.inl fun k => by simp

private theorem insertKey_some {keys keys' : Std.TreeSet String compare} {ks : List String} {s : String}
    (h : ∀ k, keys.contains k = true ↔ k ∈ ks) (ha : insertKey keys s = some keys') :
    s ∉ ks ∧ KeyMem keys' (s :: ks) := by
  unfold insertKey at ha
  split at ha
  · cases ha
  · rename_i hc
    cases ha
    refine ⟨fun hm => hc ((h _).mpr hm), Or.inl fun k => ?_⟩
    rw [Std.TreeSet.contains_insert, Bool.or_eq_true, h, List.mem_cons, beq_iff_eq, Std.compare_eq_iff_eq, eq_comm]

private theorem insertKey_none {keys : Std.TreeSet String compare} {ks : List String} {s : String}
    (h : ∀ k, keys.contains k = true ↔ k ∈ ks) (ha : insertKey keys s = none) : s ∈ ks := by
  unfold insertKey at ha
  split at ha
  · exact (h _).mp ‹_›
  · cases ha

private theorem contains_ofList (ks : List String) :
    ∀ k, (Std.TreeSet.ofList ks compare).contains k = true ↔ k ∈ ks := by
  intro k
  simp

private theorem sorted_fresh {k s : String} {ks : List String} (h : (k :: ks).Pairwise fun a b => b < a)
    (hk : k < s) : s ∉ k :: ks ∧ (s :: k :: ks).Pairwise fun a b => b < a := by
  have hall : ∀ x ∈ k :: ks, x < s := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hk
    · exact Std.lt_trans (List.rel_of_pairwise_cons h hx) hk
  exact ⟨fun hm => Std.lt_irrefl (hall s hm), List.Pairwise.cons hall h⟩

private theorem keyMem_exact {keys : Std.TreeSet String compare} {ks : List String} (hk : KeyMem keys ks)
    (he : keys.isEmpty = false) : ∀ k, keys.contains k = true ↔ k ∈ ks := by
  rcases hk with hk | hk
  · exact hk
  · rw [hk.1] at he
    cases he

private theorem keyMem_sorted {keys : Std.TreeSet String compare} {ks : List String} (hk : KeyMem keys ks)
    (he : keys.isEmpty = true) : ks.Pairwise fun a b => b < a := by
  rcases hk with hk | hk
  · have : ks = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
      rw [← hk, Std.TreeSet.contains_of_isEmpty he] at hx
      cases hx
    rw [this]
    exact List.Pairwise.nil
  · exact hk.2

private theorem addKey_some {ms : List (String × Value)} {keys keys' : Std.TreeSet String compare} {s : String}
    (hk : KeyMem keys (ms.map (·.1))) (ha : addKey ms keys s = some keys') :
    s ∉ ms.map (·.1) ∧ KeyMem keys' (s :: ms.map (·.1)) := by
  unfold addKey at ha
  split at ha
  · rename_i he
    have hp := keyMem_sorted hk he
    cases ms with
    | nil =>
      cases ha
      exact ⟨List.not_mem_nil, Or.inr ⟨he, List.pairwise_singleton _ _⟩⟩
    | cons p rest =>
      obtain ⟨k, v⟩ := p
      simp only at ha
      split at ha
      · rename_i hks
        cases ha
        exact ⟨(sorted_fresh hp hks).1, Or.inr ⟨he, (sorted_fresh hp hks).2⟩⟩
      · exact insertKey_some (contains_ofList _) ha
  · rename_i he
    exact insertKey_some (keyMem_exact hk (Bool.eq_false_iff.mpr he)) ha

private theorem addKey_none {ms : List (String × Value)} {keys : Std.TreeSet String compare} {s : String}
    (hk : KeyMem keys (ms.map (·.1))) (ha : addKey ms keys s = none) : s ∈ ms.map (·.1) := by
  unfold addKey at ha
  split at ha
  · cases ms with
    | nil => cases ha
    | cons p rest =>
      obtain ⟨k, v⟩ := p
      simp only at ha
      split at ha
      · cases ha
      · exact insertKey_none (contains_ofList _) ha
  · rename_i he
    exact insertKey_none (keyMem_exact hk (Bool.eq_false_iff.mpr he)) ha

private theorem addKey_fresh {ms : List (String × Value)} {keys : Std.TreeSet String compare} {s : String}
    (hk : KeyMem keys (ms.map (·.1))) (hs : s ∉ ms.map (·.1)) :
    ∃ keys', addKey ms keys s = some keys' ∧ KeyMem keys' (s :: ms.map (·.1)) := by
  cases h : addKey ms keys s with
  | none => exact absurd (addKey_none hk h) hs
  | some keys' => exact ⟨keys', rfl, (addKey_some hk h).2⟩

private theorem hexValue_lt {c : Char} {h : Nat} (hh : hexValue? c = some h) : h < 16 := by
  unfold hexValue? at hh
  split at hh
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    cases hh
    have : c.toNat ≤ 57 := h1.2
    omega
  · split at hh
    · rename_i _ h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      cases hh
      have : c.toNat ≤ 102 := h1.2
      omega
    · split at hh
      · rename_i _ _ h1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        cases hh
        have : c.toNat ≤ 70 := h1.2
        omega
      · cases hh

theorem hex4_some {a b c d : Char} {u : Nat} (h : hex4? a b c d = some u) :
    ∃ ha hb hc hd, hexValue? a = some ha ∧ hexValue? b = some hb ∧ hexValue? c = some hc ∧ hexValue? d = some hd ∧
      u = ha * 4096 + hb * 256 + hc * 16 + hd := by
  unfold hex4? at h
  cases ha : hexValue? a <;> cases hb : hexValue? b <;> cases hc : hexValue? c <;> cases hd : hexValue? d <;>
    simp_all [bind, Option.bind, pure]

private theorem step_plain (st : State) (key : Bool) (acc : String) {c : Char} (h1 : 0x20 ≤ c.toNat)
    (h2 : c ≠ '"') (h3 : c ≠ '\\') :
    step { st with mode := .string key acc .none } c = some { st with mode := .string key (acc.push c) .none } := by
  simp [step, stepString, strStep, strChar, h2, h3, Nat.not_lt.mpr h1]

private theorem run_escape (st : State) (key : Bool) (acc : String) {e c : Char} (he : unescape? e = some c)
    (t : List Char) :
    run { st with mode := .string key acc .none } ('\\' :: e :: t) =
      run { st with mode := .string key (acc.push c) .none } t := by
  have hu : e ≠ 'u' := by
    rintro rfl
    simp [unescape?] at he
  simp [run_cons, step, stepString, strStep, strChar, hu, he]

private theorem run_unicode (st : State) (key : Bool) (acc : String) {a b c d : Char} {u : Nat}
    (hu : hex4? a b c d = some u) (hr : u < 0xD800 ∨ 0xE000 ≤ u) (t : List Char) :
    run { st with mode := .string key acc .none } ('\\' :: 'u' :: a :: b :: c :: d :: t) =
      run { st with mode := .string key (acc.push (Char.ofNat u)) .none } t := by
  obtain ⟨ha, hb, hc, hd, hha, hhb, hhc, hhd, rfl⟩ := hex4_some hu
  have la := hexValue_lt hha
  have lb := hexValue_lt hhb
  have lc := hexValue_lt hhc
  have ld := hexValue_lt hhd
  have h1 : ¬(0xDC ≤ ha * 16 + hb ∧ ha * 16 + hb ≤ 0xDF) := by omega
  have h3 : ((ha * 16 + hb) * 16 + hc) * 16 + hd = ha * 4096 + hb * 256 + hc * 16 + hd := by omega
  have h4 : ¬(0xD800 ≤ ha * 4096 + hb * 256 + hc * 16 + hd ∧ ha * 4096 + hb * 256 + hc * 16 + hd < 0xDC00) := by omega
  simp [run_cons, step, stepString, strStep, strChar, hha, hhb, hhc, hhd, h1, h3, h4]

private theorem run_surrogates (st : State) (key : Bool) (acc : String) {a b c d e f g h : Char} {high low : Nat}
    (hh : hex4? a b c d = some high) (h1 : 0xD800 ≤ high) (h2 : high < 0xDC00) (hl : hex4? e f g h = some low)
    (h3 : 0xDC00 ≤ low) (h4 : low < 0xE000) (t : List Char) :
    run { st with mode := .string key acc .none }
      ('\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: t) =
      run { st with mode := .string key (acc.push (pairChar high low)) .none } t := by
  obtain ⟨x1, x2, x3, x4, e1, e2, e3, e4, rfl⟩ := hex4_some hh
  obtain ⟨y1, y2, y3, y4, f1, f2, f3, f4, rfl⟩ := hex4_some hl
  have l1 := hexValue_lt e1
  have l2 := hexValue_lt e2
  have l3 := hexValue_lt e3
  have l4 := hexValue_lt e4
  have m1 := hexValue_lt f1
  have m2 := hexValue_lt f2
  have m3 := hexValue_lt f3
  have m4 := hexValue_lt f4
  have k1 : ¬(0xDC ≤ x1 * 16 + x2 ∧ x1 * 16 + x2 ≤ 0xDF) := by omega
  have k3 : y1 = 0xD := by omega
  subst k3
  have k4 : 0xDC ≤ 0xD * 16 + y2 ∧ 0xD * 16 + y2 ≤ 0xDF := by omega
  have k5 : ((0xD * 16 + y2) * 16 + y3) * 16 + y4 = 0xD * 4096 + y2 * 256 + y3 * 16 + y4 := by omega
  have k6 : ((x1 * 16 + x2) * 16 + x3) * 16 + x4 = x1 * 4096 + x2 * 256 + x3 * 16 + x4 := by omega
  have k7 : 0xD800 ≤ x1 * 4096 + x2 * 256 + x3 * 16 + x4 ∧ x1 * 4096 + x2 * 256 + x3 * 16 + x4 < 0xDC00 := by omega
  simp [run_cons, step, stepString, strStep, strChar, e1, e2, e3, e4, f1, f2, f3, f4, k1, k4, pairChar, k5, k6, k7]

private theorem push_ofList (acc : String) (c : Char) (l : List Char) :
    acc.push c ++ String.ofList l = acc ++ String.ofList (c :: l) :=
  String.toList_inj.mp (by simp)

theorem chars_run : ∀ {t held : List Char}, Chars t held → ∀ (st : State) (key : Bool) (acc : String),
    run { st with mode := .string key acc .none } t =
      some { st with mode := .string key (acc ++ String.ofList held) .none }
  | _, _, .nil, st, key, acc => by
    simp [String.toList_inj.mp (show (acc ++ String.ofList []).toList = acc.toList by simp)]
  | _, _, .plain h1 h2 h3 ht, st, key, acc => by
    rw [run_cons, step_plain st key acc h1 h2 h3]
    simp only [Option.bind_some]
    rw [chars_run ht st key, push_ofList]
  | _, _, .escape he ht, st, key, acc => by
    rw [run_escape st key acc he, chars_run ht st key, push_ofList]
  | _, _, .unicode hu hr ht, st, key, acc => by
    rw [run_unicode st key acc hu hr, chars_run ht st key, push_ofList]
  | _, _, .surrogates hh h1 h2 hl h3 h4 ht, st, key, acc => by
    rw [run_surrogates st key acc hh h1 h2 hl h3 h4, chars_run ht st key, push_ofList]
    simp [pairChar]

private theorem toNat_ofNat_valid {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  simp [Char.ofNat, h, Char.ofNatAux, Char.toNat]

private theorem append_ofList_nil (s : String) : s ++ String.ofList [] = s := String.toList_inj.mp (by simp)

private theorem quote_value {st : State} (hm : st.mode = .value) :
    step st '"' = some { st with mode := .string false "" .none } := by
  simp [step, hm, stepValue, startValue]

private theorem quote_key {st : State} (hm : st.mode = .key) :
    step st '"' = some { st with mode := .string true "" .none } := by
  simp [step, hm, stepKey]

private theorem str_run {st : State} {cs : List Char} {s : String} (h : Str cs s) (hm : st.mode = .value) :
    run st cs = some (deliver st (.string s)) := by
  obtain ⟨t, held, rfl, ht, rfl⟩ := h
  rw [List.cons_append, run_cons, quote_value hm, Option.bind_some, run_append, chars_run ht st false ""]
  simp [run_cons, step, stepString, strStep, closeString]

private theorem key_run {st : State} {k : List Char} {key : String} (h : Str k key)
    {ms : List (String × Value)} {keys : Std.TreeSet String compare} {pending : String} {fs : List Frame}
    (hm : st.mode = .key) (hf : st.frames = .table ms keys pending :: fs) (hk : key ∉ ms.map (·.1))
    (hkeys : KeyMem keys (ms.map (·.1))) :
    ∃ keys', run st k = some { st with frames := .table ms keys' key :: fs, mode := .colon } ∧
      KeyMem keys' (key :: ms.map (·.1)) := by
  obtain ⟨t, held, rfl, ht, rfl⟩ := h
  obtain ⟨keys', ha, hk'⟩ := addKey_fresh hkeys hk
  refine ⟨keys', ?_, hk'⟩
  rw [List.cons_append, run_cons, quote_key hm, Option.bind_some, run_append, chars_run ht _ true ""]
  simp [run_cons, step, stepString, strStep, closeString, closeKey, hf, ha]

private theorem not_number {c : Char} (h : isNumberChar c = false) :
    c.isDigit = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E' ∧ c ≠ '+' ∧ c ≠ '-' := by
  simp only [isNumberChar, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem number_of_step {n n' : Num} {c : Char} (h : n.step c = some n') : isNumberChar c = true := by
  cases hc : isNumberChar c with
  | true => rfl
  | false =>
    obtain ⟨hd, hp, he, hE, hplus, hminus⟩ := not_number hc
    have h0 : c ≠ '0' := fun e => by subst e; exact absurd hd (by decide)
    have hx : isExp c = false := by simp [isExp, he, hE]
    exfalso
    cases hph : n.phase <;> simp [Num.step, hph, hd, hp, hx, hplus, hminus, h0] at h

private theorem step_number {st : State} {n n' : Num} {c : Char} (hm : st.mode = .number n)
    (h : n.step c = some n') : step st c = some { st with mode := .number n' } := by
  simp [step, hm, stepNumber, number_of_step h, h]

private theorem digit_ne {c d : Char} (hc : c.isDigit = true) (hd : d.isDigit = false) : c ≠ d := by
  rintro rfl
  rw [hc] at hd
  cases hd

structure NumL where
  negative : Bool
  whole : List Char
  fraction : Option (List Char)
  minus : Bool
  power : Option (List Char)
  phase : Phase

private def NumL.step (n : NumL) (c : Char) : Option NumL :=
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

private def NumL.value (n : NumL) : Value :=
  numberOf n.negative n.whole.reverse (n.fraction.map List.reverse)
    (n.power.map fun ds => if n.minus then -(digitsValue ds.reverse : Int) else (digitsValue ds.reverse : Int))

@[expose] def NumL.acc (n : NumL) : Num :=
  ⟨n.negative, DigitAcc.ofDigits (n.whole.reverse ++ (n.fraction.map List.reverse).getD []),
    n.fraction.map List.length, n.minus, n.power.map fun ds => DigitAcc.ofDigits ds.reverse, n.phase⟩

private def NumL.Ok (n : NumL) : Prop :=
  match n.phase with
  | .minus | .zero | .whole => n.fraction = none
  | .point => n.fraction = some []
  | .fraction => n.fraction.isSome
  | _ => True

private theorem step_acc {n : NumL} (h : n.Ok) (c : Char) : n.acc.step c = (n.step c).map NumL.acc := by
  rcases n with ⟨negative, whole, _ | f, minus, power, phase⟩ <;> cases phase <;> simp only [NumL.Ok] at h <;>
    simp only [Num.step, NumL.step, NumL.acc] <;> repeat' split
  all_goals simp_all [NumL.acc, DigitAcc.ofDigits, List.foldl_append, Option.map_map, Function.comp_def]

private theorem value_acc (n : NumL) : n.acc.value = n.value := by
  unfold Num.value NumL.value NumL.acc
  rw [← numberOf_acc]
  simp [Option.map_map, Function.comp_def, DigitAcc.value_digits]

@[simp] private theorem phase_acc (n : NumL) : n.acc.phase = n.phase := rfl

private theorem run_whole_digits (st : State) (n : NumL) (hn : n.phase = .whole) (hf : n.fraction = none) :
    ∀ {ds : List Char}, (∀ c ∈ ds, c.isDigit = true) →
      run { st with mode := .number n.acc } ds =
        some { st with mode := .number { n with whole := ds.reverse ++ n.whole }.acc }
  | [], _ => by simp
  | c :: ds, h => by
    have hc := h c List.mem_cons_self
    rw [run_cons, step_number (n' := { n with whole := c :: n.whole }.acc) rfl
      (by rw [step_acc (by simp [NumL.Ok, hn, hf])]; simp [NumL.step, hn, hc])]
    simp only [Option.bind_some]
    rw [run_whole_digits st { n with whole := c :: n.whole } hn hf (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

private theorem run_fraction_digits (st : State) (n : NumL) (hn : n.phase = .fraction) (hf : n.fraction.isSome) :
    ∀ {ds : List Char}, (∀ c ∈ ds, c.isDigit = true) →
      run { st with mode := .number n.acc } ds =
        some { st with mode := .number { n with fraction := n.fraction.map (ds.reverse ++ ·) }.acc }
  | [], _ => by simp
  | c :: ds, h => by
    have hc := h c List.mem_cons_self
    rw [run_cons, step_number (n' := { n with fraction := n.fraction.map (c :: ·) }.acc) rfl
      (by rw [step_acc (by simp [NumL.Ok, hn, hf])]; simp [NumL.step, hn, hc])]
    simp only [Option.bind_some]
    rw [run_fraction_digits st { n with fraction := n.fraction.map (c :: ·) } hn (by simpa using hf)
        (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [Option.map_map, Function.comp_def]

private theorem run_power_digits (st : State) (n : NumL) (hn : n.phase = .power) :
    ∀ {ds : List Char}, (∀ c ∈ ds, c.isDigit = true) →
      run { st with mode := .number n.acc } ds =
        some { st with mode := .number { n with power := n.power.map (ds.reverse ++ ·) }.acc }
  | [], _ => by simp
  | c :: ds, h => by
    have hc := h c List.mem_cons_self
    rw [run_cons, step_number (n' := { n with power := n.power.map (c :: ·) }.acc) rfl
      (by rw [step_acc (by simp [NumL.Ok, hn])]; simp [NumL.step, hn, hc])]
    simp only [Option.bind_some]
    rw [run_power_digits st { n with power := n.power.map (c :: ·) } hn (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [Option.map_map, Function.comp_def]

private theorem run_whole (st : State) (hm : st.mode = .value) (negative : Bool)
    {w : List Char} (hw : Whole w) :
    ∃ p, (p = .zero ∨ p = .whole) ∧ run st ((if negative then ['-'] else []) ++ w) =
      some { st with mode := .number (⟨negative, w.reverse, none, false, none, p⟩ : NumL).acc } := by
  obtain ⟨⟨hne, hdig⟩, hz⟩ := hw
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd := hdig d List.mem_cons_self
  have hds : ∀ c ∈ ds, c.isDigit = true := fun c hc => hdig c (List.mem_cons_of_mem _ hc)
  by_cases h0 : d = '0'
  · subst h0
    have : ds = [] := by simpa using hz rfl
    subst this
    refine ⟨.zero, Or.inl rfl, ?_⟩
    cases negative <;> simp [run_cons, step, hm, stepValue, startValue, numStart, stepNumber,
      Num.step, isNumberChar, NumL.acc, DigitAcc.ofDigits]
  · refine ⟨.whole, Or.inr rfl, ?_⟩
    have hn : ∀ x : Char, x.isDigit = false → d ≠ x := fun x hx => digit_ne hd hx
    have s1 : step st d = some { st with mode := .number (⟨false, [d], none, false, none, .whole⟩ : NumL).acc } := by
      simp [step, hm, stepValue, startValue, numStart, hn ' ' (by decide), hn ']' (by decide), hn 'n' (by decide),
        hn 't' (by decide), hn 'f' (by decide), hn '"' (by decide), hn '[' (by decide), hn '{' (by decide),
        hn '-' (by decide), h0, hd, hn '\t' (by decide), hn '\n' (by decide), hn '\r' (by decide), NumL.acc,
        DigitAcc.ofDigits]
    cases negative
    · simp only [Bool.false_eq_true, ite_false, List.nil_append]
      rw [run_cons, s1]
      simp only [Option.bind_some]
      rw [run_whole_digits st _ rfl rfl hds]
      simp
    · simp only [ite_true, List.cons_append, List.nil_append]
      have s0 : step st '-' = some { st with mode := .number (⟨true, [], none, false, none, .minus⟩ : NumL).acc } := by
        simp [step, hm, stepValue, startValue, numStart, NumL.acc, DigitAcc.ofDigits]
      rw [run_cons, s0]
      simp only [Option.bind_some]
      rw [run_cons, step_number (n' := (⟨true, [d], none, false, none, .whole⟩ : NumL).acc) rfl
        (by rw [step_acc (by simp [NumL.Ok])]; simp [NumL.step, h0, hd])]
      simp only [Option.bind_some]
      rw [run_whole_digits st _ rfl rfl hds]
      simp

private theorem run_fraction (st : State) {negative : Bool} {wr : List Char} {p : Phase} (hp : p = .zero ∨ p = .whole)
    {f : List Char} {fr : Option (List Char)} (hf : Fraction f fr) :
    run { st with mode := .number (⟨negative, wr, none, false, none, p⟩ : NumL).acc } f =
      some { st with mode := .number (⟨negative, wr, fr.map List.reverse, false, none,
        if fr.isSome then .fraction else p⟩ : NumL).acc } := by
  cases hf with
  | none => simp
  | some hds =>
    rename_i ds
    obtain ⟨hne, hdig⟩ := hds
    obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hd := hdig d List.mem_cons_self
    have hds' : ∀ c ∈ ds', c.isDigit = true := fun c hc => hdig c (List.mem_cons_of_mem _ hc)
    rw [run_cons, step_number (n' := (⟨negative, wr, some [], false, none, .point⟩ : NumL).acc) rfl
      (by rcases hp with rfl | rfl <;> rw [step_acc (by simp [NumL.Ok])] <;> simp [NumL.step])]
    simp only [Option.bind_some]
    rw [run_cons, step_number (n' := (⟨negative, wr, some [d], false, none, .fraction⟩ : NumL).acc) rfl
      (by rw [step_acc (by simp [NumL.Ok])]; simp [NumL.step, hd])]
    simp only [Option.bind_some]
    rw [run_fraction_digits st _ rfl rfl hds']
    simp

private theorem exp_step {negative : Bool} {wr : List Char} {fro : Option (List Char)} {p : Phase}
    (hp : p = .zero ∨ p = .whole ∨ p = .fraction) {e : Char} (he : e = 'e' ∨ e = 'E') :
    (⟨negative, wr, fro, false, none, p⟩ : NumL).acc.step e =
      some (⟨negative, wr, fro, false, some [], .exponent⟩ : NumL).acc := by
  rcases he with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> simp [Num.step, isExp, NumL.acc, DigitAcc.ofDigits]

private theorem run_power (st : State) {negative : Bool} {wr : List Char} {fro : Option (List Char)} (minus : Bool)
    {ds : List Char} (hds : Digits ds) :
    run { st with mode := .number (⟨negative, wr, fro, minus, some [], .sign⟩ : NumL).acc } ds =
      some { st with mode := .number (⟨negative, wr, fro, minus, some ds.reverse, .power⟩ : NumL).acc } := by
  obtain ⟨hne, hdig⟩ := hds
  obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd := hdig d List.mem_cons_self
  have hds' : ∀ c ∈ ds', c.isDigit = true := fun c hc => hdig c (List.mem_cons_of_mem _ hc)
  rw [run_cons, step_number (n' := (⟨negative, wr, fro, minus, some [d], .power⟩ : NumL).acc) rfl
    (by rw [step_acc (by simp [NumL.Ok])]; simp [NumL.step, hd])]
  simp only [Option.bind_some]
  rw [run_power_digits st _ rfl hds']
  simp

private theorem run_exponent (st : State) {negative : Bool} {wr : List Char} {fro : Option (List Char)} {p : Phase}
    (hp : p = .zero ∨ p = .whole ∨ p = .fraction) {e : List Char} {ex : Option Int} (he : Exponent e ex) :
    ∃ minus pw p', canEnd p' = true ∧
      pw.map (fun ds => if minus then -(digitsValue ds.reverse : Int) else (digitsValue ds.reverse : Int)) = ex ∧
      run { st with mode := .number (⟨negative, wr, fro, false, none, p⟩ : NumL).acc } e =
        some { st with mode := .number (⟨negative, wr, fro, minus, pw, p'⟩ : NumL).acc } := by
  cases he with
  | none => exact ⟨false, none, p, by rcases hp with rfl | rfl | rfl <;> rfl, rfl, by simp⟩
  | plain hE hds =>
    rename_i e ds
    obtain ⟨hne, hdig⟩ := hds
    obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hd := hdig d List.mem_cons_self
    have hds' : ∀ c ∈ ds', c.isDigit = true := fun c hc => hdig c (List.mem_cons_of_mem _ hc)
    refine ⟨false, some (d :: ds').reverse, .power, rfl, by simp, ?_⟩
    rw [run_cons, step_number rfl (exp_step hp hE)]
    simp only [Option.bind_some]
    rw [run_cons, step_number (n' := (⟨negative, wr, fro, false, some [d], .power⟩ : NumL).acc) rfl
      (by rw [step_acc (by simp [NumL.Ok])]
          simp [NumL.step, hd, digit_ne hd (d := '+') (by decide), digit_ne hd (d := '-') (by decide)])]
    simp only [Option.bind_some]
    rw [run_power_digits st _ rfl hds']
    simp
  | plus hE hds =>
    rename_i e ds
    refine ⟨false, some ds.reverse, .power, rfl, by simp, ?_⟩
    rw [run_cons, step_number rfl (exp_step hp hE)]
    simp only [Option.bind_some]
    rw [run_cons, step_number (n' := (⟨negative, wr, fro, false, some [], .sign⟩ : NumL).acc) rfl
      (by rw [step_acc (by simp [NumL.Ok])]; simp [NumL.step])]
    simp only [Option.bind_some]
    exact run_power st false hds
  | minus hE hds =>
    rename_i e ds
    refine ⟨true, some ds.reverse, .power, rfl, by simp, ?_⟩
    rw [run_cons, step_number rfl (exp_step hp hE)]
    simp only [Option.bind_some]
    rw [run_cons, step_number (n' := (⟨negative, wr, fro, true, some [], .sign⟩ : NumL).acc) rfl
      (by rw [step_acc (by simp [NumL.Ok])]; simp [NumL.step])]
    simp only [Option.bind_some]
    exact run_power st true hds

theorem num_run {st : State} {cs : List Char} {v : Value} (h : Number cs v) (hm : st.mode = .value) :
    ∃ st₁, run st cs = some st₁ ∧ flush st₁ = some (deliver st v) := by
  obtain ⟨negative, w, f, e, fr, ex, rfl, hw, hf, he, rfl⟩ := h
  obtain ⟨p, hp, h1⟩ := run_whole st hm negative hw
  have hp2 : (if fr.isSome then Phase.fraction else p) = .zero ∨ (if fr.isSome then Phase.fraction else p) = .whole ∨
      (if fr.isSome then Phase.fraction else p) = .fraction := by
    split
    · exact Or.inr (Or.inr rfl)
    · rcases hp with h | h <;> simp [h]
  obtain ⟨minus, pw, p', hc, hpw, h3⟩ := run_exponent st (negative := negative) (wr := w.reverse)
    (fro := fr.map List.reverse) hp2 he
  refine ⟨{ st with mode := .number (⟨negative, w.reverse, fr.map List.reverse, minus, pw, p'⟩ : NumL).acc },
    ?_, ?_⟩
  · rw [run_append, run_append, h1]
    simp only [Option.bind_some]
    rw [run_fraction st hp hf]
    simp only [Option.bind_some]
    exact h3
  · simp only [flush, Num.value?, phase_acc, hc, ite_true, Option.map_some, deliver_mode]
    congr 2
    rw [value_acc]
    simp only [NumL.value, List.reverse_reverse, Option.map_map, Function.comp_def, hpw]
    simp

private theorem pairwise_sortMembers (ms : List (String × Value)) : (sortMembers ms).Pairwise (fun a b => a.1 ≤ b.1) := by
  rw [sortMembers_eq_mergeSort]
  exact (List.pairwise_mergeSort (le := fun a b : String × Value => decide (a.1 ≤ b.1))
    (fun _ _ _ hab hbc => decide_eq_true (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      rcases (Std.le_total : a.1 ≤ b.1 ∨ b.1 ≤ a.1) with h | h
      · simp [h]
      · simp [h]) ms).imp of_decide_eq_true

private theorem sortMembers_perm (ms : List (String × Value)) : (sortMembers ms).Perm ms := by
  rw [sortMembers_eq_mergeSort]
  exact List.mergeSort_perm ms _

private theorem sortMembers_eq {ms sorted : List (String × Value)} (hperm : sorted.Perm ms)
    (hs : (sorted.map (·.1)).Pairwise (· < ·)) : sortMembers ms = sorted := by
  have hlt : sorted.Pairwise (fun a b => a.1 < b.1) := List.pairwise_map.mp hs
  have hnd : (sorted.map (·.1)).Nodup := hs.imp Std.ne_of_lt
  refine List.Perm.eq_of_pairwise (le := fun a b : String × Value => a.1 ≤ b.1) (fun a b ha hb hab hba => ?_)
    (pairwise_sortMembers ms) (hlt.imp Std.le_of_lt) ((sortMembers_perm ms).trans hperm.symm)
  have ha' : a ∈ sorted := hperm.symm.subset ((sortMembers_perm ms).subset ha)
  exact eq_of_mem_of_key hnd ha' hb (Std.le_antisymm hab hba)

private theorem sortMembers_lt {l : List (String × Value)} (h : (l.map (·.1)).Nodup) :
    ((sortMembers l).map (·.1)).Pairwise (· < ·) := by
  have hnd : ((sortMembers l).map (·.1)).Nodup := ((sortMembers_perm l).map
    (fun x : String × Value => x.1)).nodup_iff.mpr h
  have hle := pairwise_sortMembers l
  rw [List.pairwise_map]
  rw [List.Nodup, List.pairwise_map] at hnd
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ => Std.lt_of_le_of_ne h1 h2

private theorem keysDescend_pairwise : ∀ {l : List (String × Value)}, keysDescend l = true →
    (l.map (·.1)).Pairwise (fun a b => b < a)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    have h' := (Bool.and_eq_true _ _).mp h
    have ih := keysDescend_pairwise h'.2
    refine List.Pairwise.cons (fun x hx => ?_) ih
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact of_decide_eq_true h'.1
    · exact Std.lt_trans (List.rel_of_pairwise_cons ih hx') (of_decide_eq_true h'.1)

private theorem reverse_sorted {l : List (String × Value)} (h : keysDescend l = true) :
    (l.reverse.map (·.1)).Pairwise (· < ·) := by
  rw [List.map_reverse, List.pairwise_reverse]
  exact keysDescend_pairwise h

private theorem toList_buildDown : ∀ {k : String} {v : Value} {acc : Members (some k)} {rest : List (String × Value)}
    (h : keysDescend ((k, v) :: rest) = true), (buildDown k v acc rest h).toList = rest.reverse ++ (k, v) :: acc.toList
  | _, _, _, [], _ => rfl
  | _, _, _, (_, _) :: _, _ => by
    rw [buildDown, toList_buildDown]
    simp [Members.toList]

private theorem buildDown_eq {k : String} {v : Value} {rest : List (String × Value)}
    (h : keysDescend ((k, v) :: rest) = true) :
    buildDown k v .nil rest h = Members.ofSorted none ((k, v) :: rest).reverse :=
  Members.toList_inj (by rw [toList_buildDown, Members.toList_ofSorted_none (reverse_sorted h)]; simp [Members.toList])

theorem tableOfReversed_eq (ms : List (String × Value)) :
    tableOfReversed ms = Members.ofSorted none (sortMembers ms.reverse) := by
  match ms with
  | [] => rfl
  | (k, v) :: rest =>
    rw [tableOfReversed.eq_2]
    by_cases h : keysDescend ((k, v) :: rest) = true
    · rw [dite_eq_left h, buildDown_eq h, sortMembers_eq_mergeSort, mergeSort_keys (reverse_sorted h)]
    · rw [dite_eq_right h]
      split
      · rename_i hd
        split
        · rw [buildDown_eq ‹_›, ← hd, List.reverse_reverse]
        · rw [← hd, List.reverse_reverse]
      · rename_i hd
        have := (sortMembers_perm ((k, v) :: rest).reverse).length_eq
        rw [List.reverse_eq_nil_iff.mp hd] at this
        simp at this

private theorem fresh_of_keyed {ms₀ rest : List (String × Value)} {key : String} {v : Value}
    (h : ((ms₀.reverse ++ (key, v) :: rest).map (·.1)).Nodup) : key ∉ ms₀.map (·.1) := by
  intro hk
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at h
  exact h.2.2 key (by simpa [List.map_reverse] using hk) key List.mem_cons_self rfl

private theorem depth_array (a : Array Value) : (Value.array a).depth = itemsDepth a.toList + 1 := by
  cases a
  rfl

private theorem depth_table (t : Members none) : (Value.table t).depth = membersDepth t + 1 := rfl

private theorem deliver_array {st : State} {items : List Value} {fs : List Frame} (hf : st.frames = .array items :: fs)
    (v : Value) : deliver st v = { st with frames := .array (v :: items) :: fs, mode := .after } := by
  rcases st with ⟨b, fs', r, m⟩
  simp only at hf
  subst hf
  rfl

private theorem deliver_table {st : State} {ms : List (String × Value)} {keys : Std.TreeSet String compare}
    {key : String} {fs : List Frame} (hf : st.frames = .table ms keys key :: fs) (v : Value) :
    deliver st v = { st with frames := .table ((key, v) :: ms) keys key :: fs, mode := .after } := by
  rcases st with ⟨b, fs', r, m⟩
  simp only at hf
  subst hf
  rfl

private theorem deliver_reopen (st : State) (h : 0 < st.budget) (m : Mode) (v : Value) :
    deliver ⟨st.budget - 1 + 1, st.frames, st.result, m⟩ v = deliver st v := by
  rw [Nat.sub_add_cancel h]
  exact deliver_mode st m v

mutual

private theorem val_run : ∀ {cs : List Char} {v : Value}, Val cs v → ∀ (st : State), st.mode = .value →
    v.depth ≤ st.budget → ∃ st₁, run st cs = some st₁ ∧ flush st₁ = some (deliver st v)
  | _, _, .null, st, hm, _ => ⟨_, run_word st hm .null, flush_after (mode_deliver _ _)⟩
  | _, _, .true, st, hm, _ => ⟨_, run_word st hm .true, flush_after (mode_deliver _ _)⟩
  | _, _, .false, st, hm, _ => ⟨_, run_word st hm .false, flush_after (mode_deliver _ _)⟩
  | _, _, .number h, _, hm, _ => num_run h hm
  | _, _, .string h, _, hm, _ => ⟨_, str_run h hm, flush_after (mode_deliver _ _)⟩
  | _, _, .emptyArray (w := w) hw, st, hm, hd => by
    have hlt : 0 < st.budget := by
      rw [depth_array] at hd
      omega
    refine ⟨deliver st (.array #[]), ?_, flush_after (mode_deliver _ _)⟩
    have s : step st '[' =
        some { st with budget := st.budget - 1, frames := .array [] :: st.frames, mode := .value } := by
      simp [step, hm, stepValue, startValue, openFrame, hlt]
    rw [List.cons_append, run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inl rfl) hw]
    simp [run_cons, step, stepValue, closeArray]
    exact deliver_reopen st hlt _ _
  | _, _, .array (a := a) (cs := cs) (b := b) (vs := vs) ha he hb, st, hm, hd => by
    have hlt : 0 < st.budget := by
      rw [depth_array] at hd
      omega
    refine ⟨deliver st (.array vs.toArray), ?_, flush_after (mode_deliver _ _)⟩
    have s : step st '[' =
        some { st with budget := st.budget - 1, frames := .array [] :: st.frames, mode := .value } := by
      simp [step, hm, stepValue, startValue, openFrame, hlt]
    rw [show ('[' :: a ++ cs ++ b ++ [']'] : List Char) = '[' :: (a ++ (cs ++ (b ++ [']']))) by simp, run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inl rfl) ha]
    simp only [Option.bind_some]
    obtain ⟨st₁, h₁, h₂⟩ := elements_run he
      { st with budget := st.budget - 1, frames := .array [] :: st.frames, mode := .value } [] st.frames rfl rfl
      (fun x hx => by
        have := le_itemsDepth hx
        rw [depth_array] at hd
        simp at hd ⊢
        omega)
    rw [run_append, h₁]
    simp only [Option.bind_some]
    rw [flush_sep h₂ hb (c := ']') rfl [], run_append, run_gap (Or.inr (Or.inr (Or.inr rfl))) hb]
    simp [run_cons, step, stepAfter, closeArray]
    exact deliver_reopen st hlt _ _
  | _, _, .emptyTable (w := w) hw, st, hm, hd => by
    have hlt : 0 < st.budget := by
      rw [depth_table] at hd
      omega
    refine ⟨deliver st (.table .nil), ?_, flush_after (mode_deliver _ _)⟩
    have s : step st '{' =
        some { st with budget := st.budget - 1, frames := .table [] {} "" :: st.frames, mode := .key } := by
      simp [step, hm, stepValue, startValue, openFrame, hlt]
    rw [List.cons_append, run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inr (Or.inl rfl)) hw]
    simp [run_cons, step, stepKey, closeTable]
    exact deliver_reopen st hlt _ _
  | _, _, .table (a := a) (cs := cs) (b := b) (ms := ms) (t := t) ha hms hb hp, st, hm, hd => by
    have hlt : 0 < st.budget := by
      rw [depth_table] at hd
      omega
    refine ⟨deliver st (.table t), ?_, flush_after (mode_deliver _ _)⟩
    have s : step st '{' =
        some { st with budget := st.budget - 1, frames := .table [] {} "" :: st.frames, mode := .key } := by
      simp [step, hm, stepValue, startValue, openFrame, hlt]
    rw [show ('{' :: a ++ cs ++ b ++ ['}'] : List Char) = '{' :: (a ++ (cs ++ (b ++ ['}']))) by simp, run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inr (Or.inl rfl)) ha]
    simp only [Option.bind_some]
    have hnd : (ms.map (·.1)).Nodup :=
      ((hp.map (fun x : String × Value => x.1)).nodup_iff).mp (Members.toList_nodup t)
    obtain ⟨st₁, keys', p', h₁, h₂, -⟩ := pairs_run hms
      { st with budget := st.budget - 1, frames := .table [] {} "" :: st.frames, mode := .key }
      [] {} "" st.frames rfl rfl keyMem_empty (by simpa using hnd)
      (fun x hx => by
        have := Members.le_depth t x (hp.symm.subset hx)
        rw [depth_table] at hd
        simp at hd ⊢
        omega)
    rw [run_append, h₁]
    simp only [Option.bind_some]
    rw [flush_sep h₂ hb (c := '}') rfl [], run_append, run_gap (Or.inr (Or.inr (Or.inr rfl))) hb]
    simp [run_cons, step, stepAfter, closeTable, tableOfReversed_eq,
      sortMembers_eq hp (Members.toList_sorted t), Members.ofSorted_toList]
    exact deliver_reopen st hlt _ _

private theorem elements_run : ∀ {cs : List Char} {vs : List Value}, Elements cs vs →
    ∀ (st : State) (items : List Value) (fs : List Frame), st.mode = .value →
    st.frames = .array items :: fs → (∀ x ∈ vs, x.depth ≤ st.budget) →
    ∃ st₁, run st cs = some st₁ ∧
      flush st₁ = some { st with frames := .array (vs.reverse ++ items) :: fs, mode := .after }
  | _, _, .last hv, st, items, fs, hm, hf, hd => by
    obtain ⟨st₁, h₁, h₂⟩ := val_run hv st hm (hd _ List.mem_cons_self)
    exact ⟨st₁, h₁, by rw [h₂, deliver_array hf]; simp⟩
  | _, _, .cons (cs := cs) (a := a) (b := b) (rest := rest) (v := v) (vs := vs) hv ha hb hr, st, items, fs, hm, hf,
      hd => by
    obtain ⟨st₁, h₁, h₂⟩ := val_run hv st hm (hd _ List.mem_cons_self)
    rw [deliver_array hf] at h₂
    rw [show (cs ++ a ++ ',' :: b ++ rest : List Char) = cs ++ (a ++ ',' :: (b ++ rest)) by simp, run_append, h₁]
    simp only [Option.bind_some]
    rw [flush_sep h₂ ha (c := ',') rfl, run_append, run_gap (Or.inr (Or.inr (Or.inr rfl))) ha]
    simp only [Option.bind_some]
    have s : step { st with frames := .array (v :: items) :: fs, mode := .after } ',' =
        some { st with frames := .array (v :: items) :: fs, mode := .value } := by
      simp [step, stepAfter]
    rw [run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inl rfl) hb]
    simp only [Option.bind_some]
    obtain ⟨st₄, h₄, h₅⟩ := elements_run hr { st with frames := .array (v :: items) :: fs, mode := .value }
      (v :: items) fs rfl rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    exact ⟨st₄, h₄, by rw [h₅]; simp⟩

private theorem pairs_run : ∀ {cs : List Char} {ms : List (String × Value)}, Pairs cs ms →
    ∀ (st : State) (ms₀ : List (String × Value)) (keys : Std.TreeSet String compare) (pending : String)
    (fs : List Frame), st.mode = .key → st.frames = .table ms₀ keys pending :: fs →
    KeyMem keys (ms₀.map (·.1)) → ((ms₀.reverse ++ ms).map (·.1)).Nodup →
    (∀ x ∈ ms, x.2.depth ≤ st.budget) →
    ∃ st₁ keys' pending', run st cs = some st₁ ∧
      flush st₁ = some { st with frames := .table (ms.reverse ++ ms₀) keys' pending' :: fs, mode := .after } ∧
      KeyMem keys' ((ms.reverse ++ ms₀).map (·.1))
  | _, _, .last (k := k) (a := a) (b := b) (cs := cs) (key := key) (v := v) hk ha hb hv, st, ms₀, keys, pending, fs,
      hm, hf, hkeys, hkd, hd => by
    obtain ⟨keys₁, hk₁, hkm⟩ := key_run hk hm hf (fresh_of_keyed hkd) hkeys
    rw [show (k ++ a ++ ':' :: b ++ cs : List Char) = k ++ (a ++ ':' :: (b ++ cs)) by simp, run_append, hk₁]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inr (Or.inr (Or.inl rfl))) ha]
    simp only [Option.bind_some]
    have s : step { st with frames := .table ms₀ keys₁ key :: fs, mode := .colon } ':' =
        some { st with frames := .table ms₀ keys₁ key :: fs, mode := .value } := by
      simp [step, stepColon]
    rw [run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inl rfl) hb]
    simp only [Option.bind_some]
    obtain ⟨st₁, h₁, h₂⟩ := val_run hv { st with frames := .table ms₀ keys₁ key :: fs, mode := .value } rfl
      (hd _ List.mem_cons_self)
    refine ⟨st₁, keys₁, key, h₁, ?_, ?_⟩
    · rw [h₂, deliver_table rfl]
      simp
    · simpa using hkm
  | _, _, .cons (k := k) (a := a) (b := b) (cs := cs) (c := c) (d := d) (rest := rest) (key := key) (v := v)
      (ms := ms) hk ha hb hv hc hd' hr, st, ms₀, keys, pending, fs, hm, hf, hkeys, hkd, hd => by
    obtain ⟨keys₁, hk₁, hkm⟩ := key_run hk hm hf (fresh_of_keyed hkd) hkeys
    rw [show (k ++ a ++ ':' :: b ++ cs ++ c ++ ',' :: d ++ rest : List Char) =
      k ++ (a ++ ':' :: (b ++ (cs ++ (c ++ ',' :: (d ++ rest))))) by simp, run_append, hk₁]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inr (Or.inr (Or.inl rfl))) ha]
    simp only [Option.bind_some]
    have s : step { st with frames := .table ms₀ keys₁ key :: fs, mode := .colon } ':' =
        some { st with frames := .table ms₀ keys₁ key :: fs, mode := .value } := by
      simp [step, stepColon]
    rw [run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inl rfl) hb]
    simp only [Option.bind_some]
    obtain ⟨st₁, h₁, h₂⟩ := val_run hv { st with frames := .table ms₀ keys₁ key :: fs, mode := .value } rfl
      (hd _ List.mem_cons_self)
    rw [deliver_table rfl] at h₂
    rw [run_append, h₁]
    simp only [Option.bind_some]
    rw [flush_sep h₂ hc (c := ',') rfl, run_append, run_gap (Or.inr (Or.inr (Or.inr rfl))) hc]
    simp only [Option.bind_some]
    have s2 : step { st with frames := .table ((key, v) :: ms₀) keys₁ key :: fs, mode := .after } ',' =
        some { st with frames := .table ((key, v) :: ms₀) keys₁ key :: fs, mode := .key } := by
      simp [step, stepAfter]
    rw [run_cons, s2]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inr (Or.inl rfl)) hd']
    simp only [Option.bind_some]
    obtain ⟨st₄, keys', p', h₄, h₅, h₆⟩ := pairs_run hr
      { st with frames := .table ((key, v) :: ms₀) keys₁ key :: fs, mode := .key } ((key, v) :: ms₀) keys₁ key fs
      rfl rfl (by simpa using hkm) (by simpa using hkd)
      (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    refine ⟨st₄, keys', p', h₄, by rw [h₅]; simp, by simpa using h₆⟩

end

theorem text_run {d : Nat} {cs : List Char} {v : Value} (h : Strict cs v) (hd : v.depth ≤ d) :
    (run (start d) cs).bind finish = some v := by
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := h
  rw [run_append, run_append, run_gap (Or.inl rfl) ha]
  simp only [Option.bind_some]
  obtain ⟨st₁, h₁, h₂⟩ := val_run hb (start d) rfl (by simpa [start] using hd)
  rw [h₁]
  simp only [Option.bind_some]
  cases c with
  | nil => simp [finish, h₂, done, deliver, start]
  | cons x c' =>
    rw [run_flush h₂ (gap_number ((gap_iff.mp hc) x List.mem_cons_self)),
      run_gap (Or.inr (Or.inr (Or.inr (mode_deliver _ _)))) hc]
    simp [finish, flush, done, deliver, start]

private theorem chars_append : ∀ {t held : List Char}, Chars t held → ∀ {t' held' : List Char}, Chars t' held' →
    Chars (t ++ t') (held ++ held')
  | _, _, .nil, _, _, h => h
  | _, _, .plain h1 h2 h3 ht, _, _, h => .plain h1 h2 h3 (chars_append ht h)
  | _, _, .escape he ht, _, _, h => .escape he (chars_append ht h)
  | _, _, .unicode hu hr ht, _, _, h => .unicode hu hr (chars_append ht h)
  | _, _, .surrogates hh h1 h2 hl h3 h4 ht, _, _, h => .surrogates hh h1 h2 hl h3 h4 (chars_append ht h)

@[expose] def hexOf (ds : List Char) : Option Nat := ds.foldlM (fun acc c => (hexValue? c).map (acc * 16 + ·)) 0

@[expose] def StrPre (tok : List Char) (held : String) : Escape → Prop
  | .none => Chars tok held.toList
  | .backslash => ∃ t, tok = t ++ ['\\'] ∧ Chars t held.toList
  | .unicode n code => ∃ t ds, tok = t ++ '\\' :: 'u' :: ds ∧ Chars t held.toList ∧ hexOf ds = some code ∧
      ds.length = n ∧ n < 4 ∧ (n = 2 → ¬(0xDC ≤ code ∧ code ≤ 0xDF)) ∧ (n = 3 → ¬(0xDC ≤ code / 16 ∧ code / 16 ≤ 0xDF))
  | .high h => ∃ t ds, tok = t ++ '\\' :: 'u' :: ds ∧ Chars t held.toList ∧ hexOf ds = some h ∧ ds.length = 4 ∧
      0xD800 ≤ h ∧ h < 0xDC00
  | .highBackslash h => ∃ t ds, tok = t ++ '\\' :: 'u' :: ds ++ ['\\'] ∧ Chars t held.toList ∧ hexOf ds = some h ∧
      ds.length = 4 ∧ 0xD800 ≤ h ∧ h < 0xDC00
  | .low h n code => ∃ t ds ds', tok = t ++ '\\' :: 'u' :: ds ++ '\\' :: 'u' :: ds' ∧ Chars t held.toList ∧
      hexOf ds = some h ∧ ds.length = 4 ∧ 0xD800 ≤ h ∧ h < 0xDC00 ∧ hexOf ds' = some code ∧ ds'.length = n ∧ n < 4 ∧
      (n = 1 → code = 0xD) ∧ (n = 2 → 0xDC ≤ code ∧ code ≤ 0xDF) ∧ (n = 3 → 0xDC ≤ code / 16 ∧ code / 16 ≤ 0xDF)

@[expose] def fracText : Option (List Char) → List Char
  | none => []
  | some f => '.' :: f.reverse

@[expose] def FracOk : Option (List Char) → Prop
  | none => True
  | some f => Digits f.reverse

@[expose] def NumPreL (tok : List Char) (n : NumL) : Prop :=
  ∃ body, tok = (if n.negative then ['-'] else []) ++ body ∧
    match n.phase with
    | .minus => body = [] ∧ n.negative = true ∧ n.fraction = none ∧ n.power = none ∧ n.minus = false
    | .zero => body = ['0'] ∧ n.whole = ['0'] ∧ n.fraction = none ∧ n.power = none ∧ n.minus = false
    | .whole => body = n.whole.reverse ∧ Whole body ∧ body.head? ≠ some '0' ∧ n.fraction = none ∧ n.power = none ∧
        n.minus = false
    | .point => body = n.whole.reverse ++ ['.'] ∧ Whole n.whole.reverse ∧ n.fraction = some [] ∧ n.power = none ∧
        n.minus = false
    | .fraction => ∃ f, n.fraction = some f ∧ body = n.whole.reverse ++ fracText n.fraction ∧ Whole n.whole.reverse ∧
        Digits f.reverse ∧ n.power = none ∧ n.minus = false
    | .exponent => ∃ e, (e = 'e' ∨ e = 'E') ∧ body = n.whole.reverse ++ fracText n.fraction ++ [e] ∧
        Whole n.whole.reverse ∧ FracOk n.fraction ∧ n.power = some [] ∧ n.minus = false
    | .sign => ∃ e s, (e = 'e' ∨ e = 'E') ∧ (s = '+' ∧ n.minus = false ∨ s = '-' ∧ n.minus = true) ∧
        body = n.whole.reverse ++ fracText n.fraction ++ [e, s] ∧ Whole n.whole.reverse ∧ FracOk n.fraction ∧
        n.power = some []
    | .power => ∃ e s p, (e = 'e' ∨ e = 'E') ∧ (s = [] ∧ n.minus = false ∨ s = ['+'] ∧ n.minus = false ∨
          s = ['-'] ∧ n.minus = true) ∧ n.power = some p ∧
        body = n.whole.reverse ++ fracText n.fraction ++ e :: s ++ p.reverse ∧ Whole n.whole.reverse ∧
        FracOk n.fraction ∧ Digits p.reverse

@[expose] def NumPre (tok : List Char) (n : Num) : Prop := ∃ nl : NumL, nl.acc = n ∧ NumPreL tok nl

private theorem numPreL_ok {tok : List Char} {n : NumL} (h : NumPreL tok n) : n.Ok := by
  obtain ⟨body, -, hph⟩ := h
  unfold NumL.Ok
  cases hp : n.phase <;> rw [hp] at hph <;> simp only
  · exact hph.2.2.1
  · exact hph.2.2.1
  · exact hph.2.2.2.1
  · exact hph.2.2.1
  · obtain ⟨f, hf, -⟩ := hph
    simp [hf]

theorem hexOf_snoc (ds : List Char) (c : Char) :
    hexOf (ds ++ [c]) = (hexOf ds).bind fun acc => (hexValue? c).map (acc * 16 + ·) := by
  simp only [hexOf, List.foldlM_append, List.foldlM_cons, List.foldlM_nil]
  cases List.foldlM (fun acc c => (hexValue? c).map (acc * 16 + ·)) 0 ds with
  | none => rfl
  | some acc =>
    simp only [bind, Option.bind]
    cases hexValue? c <;> rfl

private theorem foldl_hex_lt : ∀ (ds : List Char) (acc r : Nat),
    ds.foldlM (fun acc c => (hexValue? c).map (acc * 16 + ·)) acc = some r → r < (acc + 1) * 16 ^ ds.length
  | [], acc, r, h => by
    simp at h
    subst h
    simp
  | c :: ds, acc, r, h => by
    simp only [List.foldlM_cons] at h
    cases hc : hexValue? c with
    | none => simp [hc, bind, Option.bind] at h
    | some x =>
      simp only [hc, Option.map_some, bind, Option.bind] at h
      have h1 := foldl_hex_lt ds (acc * 16 + x) r h
      have h2 := hexValue_lt hc
      have h3 : (acc * 16 + x + 1) * 16 ^ ds.length ≤ (acc + 1) * 16 * 16 ^ ds.length :=
        Nat.mul_le_mul_right _ (by omega)
      rw [List.length_cons, Nat.pow_succ]
      calc r < (acc * 16 + x + 1) * 16 ^ ds.length := h1
        _ ≤ (acc + 1) * 16 * 16 ^ ds.length := h3
        _ = (acc + 1) * (16 ^ ds.length * 16) := by rw [Nat.mul_comm (16 ^ ds.length) 16, Nat.mul_assoc]

private theorem hexOf_lt {ds : List Char} {code : Nat} (h : hexOf ds = some code) : code < 16 ^ ds.length := by
  have := foldl_hex_lt ds 0 code h
  simpa using this

theorem four_of_length {ds : List Char} (h : ds.length = 4) : ∃ a b c d, ds = [a, b, c, d] := by
  match ds, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

theorem hex4_of_hexOf {a b c d : Char} {u : Nat} (h : hexOf
    [a, b, c, d] = some u) : hex4? a b c d = some u := by
  simp only [hexOf, List.foldlM_cons, List.foldlM_nil] at h
  unfold hex4?
  cases ha : hexValue? a <;> cases hb : hexValue? b <;> cases hc : hexValue? c <;> cases hd : hexValue? d <;>
    simp_all [bind, Option.bind, pure]
  omega

private theorem strPre_step {tok : List Char} {held : String} {e : Escape} {c : Char} {held' : String} {e' : Escape}
    (h : StrPre tok held e) (hq : e = .none → c ≠ '"') (hs : strChar held e c = some (held', e')) :
    StrPre (tok ++ [c]) held' e' := by
  cases e with
  | none =>
    have hq' := hq rfl
    by_cases h1 : c = '\\'
    · subst h1
      simp [strChar] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨tok, rfl, h⟩
    · by_cases h2 : c.toNat < 0x20
      · simp [strChar, h1, h2] at hs
      · simp [strChar, h1, h2] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have := chars_append h (Chars.plain (Nat.le_of_not_lt h2) hq' h1 Chars.nil)
        simpa [StrPre] using this
  | backslash =>
    obtain ⟨t, rfl, ht⟩ := h
    by_cases h1 : c = 'u'
    · subst h1
      simp [strChar] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨t, [], by simp, ht, rfl, rfl, by omega, by omega, by omega⟩
    · simp only [strChar, h1, ite_false] at hs
      cases hu : unescape? c with
      | none => simp [hu] at hs
      | some d =>
        simp [hu] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have := chars_append ht (Chars.escape (t := []) (held := []) hu Chars.nil)
        simpa [StrPre] using this
  | unicode n code =>
    obtain ⟨t, ds, rfl, ht, hds, hlen, hn, h2, h3⟩ := h
    have hb := hexOf_lt hds
    cases hx : hexValue? c with
    | none => simp [strChar, hx] at hs
    | some x =>
      have hxl := hexValue_lt hx
      have hds' : hexOf (ds ++ [c]) = some (code * 16 + x) := by simp [hexOf_snoc, hds, hx]
      simp only [strChar, hx] at hs
      by_cases k1 : n = 1 ∧ 0xDC ≤ code * 16 + x ∧ code * 16 + x ≤ 0xDF
      · simp [k1] at hs
      · rw [ite_eq_right k1] at hs
        by_cases k2 : n < 3
        · rw [ite_eq_left k2] at hs
          simp at hs
          obtain ⟨rfl, rfl⟩ := hs
          refine ⟨t, ds ++ [c], by simp, ht, hds', by simp [hlen], by omega, fun e2 => ?_, fun e3 => ?_⟩
          · have : n = 1 := by omega
            subst this
            exact k1 ∘ fun h => ⟨rfl, h⟩
          · have : n = 2 := by omega
            subst this
            have := h2 rfl
            have : (code * 16 + x) / 16 = code := by omega
            omega
        · rw [ite_eq_right k2] at hs
          have hn3 : n = 3 := by omega
          subst hn3
          obtain ⟨a, b, c', d, he⟩ := four_of_length (ds := ds ++ [c]) (by simp [hlen])
          rw [he] at hds'
          have hhex := hex4_of_hexOf hds'
          rw [hlen] at hb
          have := h3 rfl
          by_cases k3 : 0xD800 ≤ code * 16 + x ∧ code * 16 + x < 0xDC00
          · rw [ite_eq_left k3] at hs
            simp at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact ⟨t, [a, b, c', d], by simp [← he], ht, hds', rfl, k3.1, k3.2⟩
          · rw [ite_eq_right k3] at hs
            simp at hs
            obtain ⟨rfl, rfl⟩ := hs
            have hr : code * 16 + x < 0xD800 ∨ 0xE000 ≤ code * 16 + x := by
              simp at hb
              omega
            have := chars_append ht (Chars.unicode (t := []) (held := []) hhex hr Chars.nil)
            simp only [StrPre]
            rw [show t ++ '\\' :: 'u' :: ds ++ [c] = t ++ ['\\', 'u', a, b, c', d] by simp [← he]]
            simpa using this
  | high h =>
    obtain ⟨t, ds, rfl, ht, hds, hlen, h1, h2⟩ := h
    by_cases k : c = '\\'
    · subst k
      simp [strChar] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨t, ds, by simp, ht, hds, hlen, h1, h2⟩
    · simp [strChar, k] at hs
  | highBackslash h =>
    obtain ⟨t, ds, rfl, ht, hds, hlen, h1, h2⟩ := h
    by_cases k : c = 'u'
    · subst k
      simp [strChar] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨t, ds, [], by simp, ht, hds, hlen, h1, h2, rfl, rfl, by omega, by omega, by omega, by omega⟩
    · simp [strChar, k] at hs
  | low h n code =>
    obtain ⟨t, ds, ds', rfl, ht, hds, hlen, h1, h2, hds2, hlen', hn, q1, q2, q3⟩ := h
    have hb := hexOf_lt hds2
    cases hx : hexValue? c with
    | none => simp [strChar, hx] at hs
    | some x =>
      have hxl := hexValue_lt hx
      have hds'' : hexOf (ds' ++ [c]) = some (code * 16 + x) := by simp [hexOf_snoc, hds2, hx]
      simp only [strChar, hx] at hs
      by_cases k0 : n = 0
      · subst k0
        rw [ite_eq_left rfl] at hs
        have hc0 : code = 0 := by
          rw [hlen'] at hb
          simp at hb
          omega
        by_cases k : code * 16 + x = 0xD
        · rw [ite_eq_left k] at hs
          simp at hs
          obtain ⟨rfl, rfl⟩ := hs
          exact ⟨t, ds, ds' ++ [c], by simp, ht, hds, hlen, h1, h2, hds'', by simp [hlen'], by omega,
            fun _ => k, by omega, by omega⟩
        · simp [k] at hs
      · rw [ite_eq_right k0] at hs
        by_cases k1 : n = 1
        · subst k1
          rw [ite_eq_left rfl] at hs
          by_cases k : 0xDC ≤ code * 16 + x ∧ code * 16 + x ≤ 0xDF
          · rw [ite_eq_left k] at hs
            simp at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact ⟨t, ds, ds' ++ [c], by simp, ht, hds, hlen, h1, h2, hds'', by simp [hlen'], by omega,
              by omega, fun _ => k, by omega⟩
          · simp [k] at hs
        · rw [ite_eq_right k1] at hs
          by_cases k2 : n = 2
          · subst k2
            rw [ite_eq_left rfl] at hs
            simp at hs
            obtain ⟨rfl, rfl⟩ := hs
            have := q2 rfl
            exact ⟨t, ds, ds' ++ [c], by simp, ht, hds, hlen, h1, h2, hds'', by simp [hlen'], by omega,
              by omega, by omega, fun _ => by omega⟩
          · rw [ite_eq_right k2] at hs
            have hn3 : n = 3 := by omega
            subst hn3
            simp at hs
            obtain ⟨rfl, rfl⟩ := hs
            have := q3 rfl
            obtain ⟨a, b, c', d, rfl⟩ := four_of_length hlen
            obtain ⟨e, f, g, k, he⟩ := four_of_length (ds := ds' ++ [c]) (by simp [hlen'])
            rw [he] at hds''
            have hhi := hex4_of_hexOf hds
            have hlo := hex4_of_hexOf hds''
            rw [hlen'] at hb
            simp at hb
            have hr1 : 0xDC00 ≤ code * 16 + x := by omega
            have hr2 : code * 16 + x < 0xE000 := by omega
            have := chars_append ht (Chars.surrogates (t := []) (held := []) hhi h1 h2 hlo hr1 hr2 Chars.nil)
            simp only [StrPre]
            rw [show t ++ '\\' :: 'u' :: [a, b, c', d] ++ '\\' :: 'u' :: ds' ++ [c] =
              t ++ ['\\', 'u', a, b, c', d, '\\', 'u', e, f, g, k] by simp [← he]]
            simpa [pairChar] using this

private theorem digits_single {c : Char} (hc : c.isDigit = true) : Digits [c] := ⟨by simp, by simp [hc]⟩

private theorem digits_snoc {d : List Char} (hd : Digits d) {c : Char} (hc : c.isDigit = true) : Digits (d ++ [c]) :=
  ⟨by simp, fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hd.2 x h
    · simp at h
      subst h
      exact hc⟩

private theorem whole_single {c : Char} (hc : c.isDigit = true) : Whole [c] :=
  ⟨digits_single hc, fun h => by simp at h; simp [h]⟩

private theorem whole_snoc {w : List Char} (hw : Whole w) (h0 : w.head? ≠ some '0') {c : Char} (hc : c.isDigit = true) :
    Whole (w ++ [c]) ∧ (w ++ [c]).head? ≠ some '0' := by
  have hne : w ≠ [] := hw.1.1
  obtain ⟨x, w', rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨⟨digits_snoc hw.1 hc, fun h => ?_⟩, by simpa using h0⟩
  simp at h h0
  exact absurd h h0

private theorem fraction_of_fracOk {fr : Option (List Char)} (h : FracOk fr) : Fraction (fracText fr)
    (fr.map List.reverse) := by
  cases fr with
  | none => exact .none
  | some f => exact .some h

private theorem numPreL_number {tok : List Char} {n : NumL} (h : NumPreL tok n)
    (hc : canEnd n.phase = true) : Rfc8259.Number tok n.value := by
  obtain ⟨body, rfl, hph⟩ := h
  cases hp : n.phase <;> rw [hp] at hph <;> simp [canEnd, hp] at hc
  · obtain ⟨rfl, hw, hf, hpw, -⟩ := hph
    exact ⟨n.negative, ['0'], [], [], none, none, by simp, whole_single (by decide), .none, .none,
      by simp [NumL.value, hw, hf, hpw]⟩
  · obtain ⟨rfl, hw, -, hf, hpw, -⟩ := hph
    exact ⟨n.negative, n.whole.reverse, [], [], none, none, by simp, hw, .none, .none, by simp [NumL.value, hf, hpw]⟩
  · obtain ⟨f, hf, rfl, hw, hd, hpw, -⟩ := hph
    exact ⟨n.negative, n.whole.reverse, fracText n.fraction, [], n.fraction.map List.reverse, none, by simp,
      hw, fraction_of_fracOk (by rw [hf]; exact hd), .none, by simp [NumL.value, hpw]⟩
  · obtain ⟨e, s, p, he, hs, hpw, rfl, hw, hfr, hd⟩ := hph
    rcases hs with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · exact ⟨n.negative, n.whole.reverse, fracText n.fraction, e :: p.reverse, n.fraction.map List.reverse,
        some (digitsValue p.reverse), by simp, hw, fraction_of_fracOk hfr, .plain he hd,
        by simp [NumL.value, hpw, hm]⟩
    · exact ⟨n.negative, n.whole.reverse, fracText n.fraction, e :: '+' :: p.reverse, n.fraction.map List.reverse,
        some (digitsValue p.reverse), by simp, hw, fraction_of_fracOk hfr, .plus he hd,
        by simp [NumL.value, hpw, hm]⟩
    · exact ⟨n.negative, n.whole.reverse, fracText n.fraction, e :: '-' :: p.reverse, n.fraction.map List.reverse,
        some (-(digitsValue p.reverse : Int)), by simp, hw, fraction_of_fracOk hfr, .minus he hd,
        by simp [NumL.value, hpw, hm]⟩

private theorem numPre_number {tok : List Char} {n : Num} (h : NumPre tok n)
    (hc : canEnd n.phase = true) : Rfc8259.Number tok n.value := by
  obtain ⟨nl, rfl, hl⟩ := h
  rw [value_acc]
  exact numPreL_number hl hc

private theorem exp_cases {c : Char} (h : isExp c = true) : c = 'e' ∨ c = 'E' := by
  simpa [isExp] using h

private theorem numPreL_step {tok : List Char} {n n' : NumL} {c : Char} (h : NumPreL tok n)
    (hs : n.step c = some n') : NumPreL (tok ++ [c]) n' := by
  obtain ⟨body, rfl, hph⟩ := h
  unfold NumL.step at hs
  cases hp : n.phase <;> rw [hp] at hph <;> simp only [hp] at hs
  · obtain ⟨rfl, hneg, hf, hpw, hm⟩ := hph
    split at hs
    · rename_i h0
      subst h0
      cases hs
      exact ⟨['0'], by simp, rfl, rfl, hf, hpw, hm⟩
    · split at hs
      · rename_i h0 hd
        cases hs
        exact ⟨[c], by simp, rfl, whole_single hd, by simpa using h0, hf, hpw, hm⟩
      · cases hs
  · obtain ⟨rfl, hw, hf, hpw, hm⟩ := hph
    split at hs
    · rename_i h1
      subst h1
      cases hs
      exact ⟨['0', '.'], by simp, by simp [hw], by simpa [hw] using whole_single (c := '0') (by decide), rfl, hpw, hm⟩
    · split at hs
      · rename_i _ he
        cases hs
        exact ⟨['0', c], by simp, c, exp_cases he, by simp [hw, hf, fracText],
          by simpa [hw] using whole_single (c := '0') (by decide), by simp [hf, FracOk], rfl, hm⟩
      · cases hs
  · obtain ⟨rfl, hw, h0, hf, hpw, hm⟩ := hph
    split at hs
    · rename_i hd
      cases hs
      obtain ⟨hw', h0'⟩ := whole_snoc hw h0 hd
      exact ⟨n.whole.reverse ++ [c], by simp, by simp, by simpa using hw', by simpa using h0', hf, hpw, hm⟩
    · split at hs
      · rename_i _ h1
        subst h1
        cases hs
        exact ⟨n.whole.reverse ++ ['.'], by simp, rfl, hw, rfl, hpw, hm⟩
      · split at hs
        · rename_i _ _ he
          cases hs
          exact ⟨n.whole.reverse ++ [c], by simp, c, exp_cases he, by simp [hf, fracText], hw, by simp [hf, FracOk],
            rfl, hm⟩
        · cases hs
  · obtain ⟨rfl, hw, hf, hpw, hm⟩ := hph
    split at hs
    · rename_i hd
      cases hs
      exact ⟨n.whole.reverse ++ ['.', c], by simp, [c], rfl, by simp [fracText], hw, by simpa using digits_single hd,
        hpw, hm⟩
    · cases hs
  · obtain ⟨f, hf, rfl, hw, hd, hpw, hm⟩ := hph
    split at hs
    · rename_i hc
      cases hs
      exact ⟨n.whole.reverse ++ fracText n.fraction ++ [c], by simp, c :: f, by simp [hf],
        by simp [hf, fracText], hw, by simpa using digits_snoc hd hc, hpw, hm⟩
    · split at hs
      · rename_i _ he
        cases hs
        exact ⟨n.whole.reverse ++ fracText n.fraction ++ [c], by simp, c, exp_cases he, by simp, hw,
          by simpa [hf, FracOk] using hd, rfl, hm⟩
      · cases hs
  · obtain ⟨e, he, rfl, hw, hfr, hpw, hm⟩ := hph
    split at hs
    · rename_i h1
      subst h1
      cases hs
      exact ⟨n.whole.reverse ++ fracText n.fraction ++ [e] ++ ['+'], by simp, e, '+', he, Or.inl ⟨rfl, hm⟩,
        by simp, hw, hfr, hpw⟩
    · split at hs
      · rename_i _ h1
        subst h1
        cases hs
        exact ⟨n.whole.reverse ++ fracText n.fraction ++ [e] ++ ['-'], by simp, e, '-', he, Or.inr ⟨rfl, rfl⟩,
          by simp, hw, hfr, hpw⟩
      · split at hs
        · rename_i _ _ hd
          cases hs
          exact ⟨n.whole.reverse ++ fracText n.fraction ++ [e] ++ [c], by simp, e, [], [c], he, Or.inl ⟨rfl, hm⟩,
            rfl, by simp, hw, hfr, by simpa using digits_single hd⟩
        · cases hs
  · obtain ⟨e, s, he, hsgn, rfl, hw, hfr, hpw⟩ := hph
    split at hs
    · rename_i hd
      cases hs
      refine ⟨n.whole.reverse ++ fracText n.fraction ++ [e, s] ++ [c], by simp, e, [s], [c], he, ?_, rfl, by simp, hw,
        hfr, by simpa using digits_single hd⟩
      rcases hsgn with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
      · exact Or.inr (Or.inl ⟨rfl, hm⟩)
      · exact Or.inr (Or.inr ⟨rfl, hm⟩)
    · cases hs
  · obtain ⟨e, s, p, he, hsgn, hpw, rfl, hw, hfr, hd⟩ := hph
    split at hs
    · rename_i hc
      cases hs
      exact ⟨n.whole.reverse ++ fracText n.fraction ++ e :: s ++ p.reverse ++ [c], by simp, e, s, c :: p, he, hsgn,
        by simp [hpw], by simp, hw, hfr, by simpa using digits_snoc hd hc⟩
    · cases hs

private theorem numPre_step {tok : List Char} {n n' : Num} {c : Char} (h : NumPre tok n)
    (hs : n.step c = some n') : NumPre (tok ++ [c]) n' := by
  obtain ⟨nl, rfl, hl⟩ := h
  rw [step_acc (numPreL_ok hl)] at hs
  obtain ⟨nl', hs', rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨nl', rfl, numPreL_step hl hs'⟩

private theorem strPre_start : StrPre [] "" .none := by
  simpa [StrPre] using Chars.nil

private theorem str_close {tok : List Char} {held : String} (h : StrPre tok held .none) :
    Str ('"' :: tok ++ ['"']) held :=
  ⟨tok, held.toList, rfl, h, String.ofList_toList.symm⟩

private theorem numPre_start {c : Char} {n : Num} (h : numStart c = some n) : NumPre [c] n := by
  simp only [numStart] at h
  split at h
  · rename_i hc
    cases h
    subst hc
    exact ⟨⟨true, [], none, false, none, .minus⟩, rfl, [], by simp, rfl, rfl, rfl, rfl, rfl⟩
  · split at h
    · rename_i _ hc
      cases h
      subst hc
      exact ⟨⟨false, ['0'], none, false, none, .zero⟩, rfl, ['0'], by simp, rfl, rfl, rfl, rfl, rfl⟩
    · split at h
      · rename_i _ h8 h9
        cases h
        exact ⟨⟨false, [c], none, false, none, .whole⟩, rfl, [c], by simp, rfl, whole_single h9, by simpa using h8,
          rfl, rfl, rfl⟩
      · cases h

private theorem numPre_value {tok : List Char} {n : Num} {v : Value} (h : NumPre tok n) (hv : n.value? = some v) :
    Number tok v := by
  simp only [Num.value?] at hv
  split at hv
  · rename_i hc
    cases hv
    exact numPre_number h hc
  · cases hv

private theorem depth_number {cs : List Char} {v : Value} (h : Number cs v) : v.depth = 0 := by
  obtain ⟨_, _, _, _, fraction, exponent, -, -, -, -, rfl⟩ := h
  cases fraction <;> cases exponent <;> rfl

@[expose] def ItemPos (items : List Value) (t : List Char) : Prop :=
  (items = [] ∧ ∃ a, t = '[' :: a ∧ Ws a) ∨
    ∃ a es b c, t = '[' :: a ++ es ++ b ++ ',' :: c ∧ Ws a ∧ Elements es items.reverse ∧ Ws b ∧ Ws c

@[expose] def ItemsAfter (items : List Value) (t : List Char) : Prop :=
  ∃ a es b, t = '[' :: a ++ es ++ b ∧ Ws a ∧ Elements es items.reverse ∧ Ws b

@[expose] def KeyPos (ms : List (String × Value)) (t : List Char) : Prop :=
  (ms = [] ∧ ∃ a, t = '{' :: a ∧ Ws a) ∨
    ∃ a mt b c, t = '{' :: a ++ mt ++ b ++ ',' :: c ∧ Ws a ∧ Pairs mt ms.reverse ∧ Ws b ∧ Ws c

@[expose] def ColonPos (ms : List (String × Value)) (key : String) (t : List Char) : Prop :=
  ∃ t₀ k b, t = t₀ ++ k ++ b ∧ KeyPos ms t₀ ∧ Str k key ∧ Ws b

@[expose] def MemberPos (ms : List (String × Value)) (key : String) (t : List Char) : Prop :=
  ∃ t₀ c, t = t₀ ++ ':' :: c ∧ ColonPos ms key t₀ ∧ Ws c

@[expose] def PairsAfter (ms : List (String × Value)) (t : List Char) : Prop :=
  ∃ a mt b, t = '{' :: a ++ mt ++ b ∧ Ws a ∧ Pairs mt ms.reverse ∧ Ws b

@[expose] def ItemsOk (budget n : Nat) (items : List Value) : Prop := ∀ x ∈ items, x.depth + n + 1 ≤ budget

@[expose] def MembersOk (budget n : Nat) (ms : List (String × Value)) : Prop :=
  (∀ x ∈ ms, x.2.depth + n + 1 ≤ budget) ∧ (ms.reverse.map (·.1)).Nodup

@[expose] def Outer (budget : Nat) : List Frame → Option Value → List Char → Prop
  | [], r, t => r = none ∧ Ws t
  | .array items :: fs, r, t => ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Outer budget fs r t₁ ∧ ItemsOk budget fs.length items ∧
      ItemPos items t₂
  | .table ms keys key :: fs, r, t => ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Outer budget fs r t₁ ∧
      MembersOk budget fs.length ms ∧ key ∉ ms.map (·.1) ∧ KeyMem keys (key :: ms.map (·.1)) ∧ MemberPos ms key t₂

@[expose] def Inv (cs : List Char) (st : State) : Prop :=
  match st.mode, st.frames with
  | .value, fs => Outer (st.budget + fs.length) fs st.result cs
  | .literal w k, fs => ∃ pre, cs = pre ++ w.chars.take k ∧ 0 < k ∧ k < w.chars.length ∧
      Outer (st.budget + fs.length) fs st.result pre
  | .number n, fs => ∃ pre tok, cs = pre ++ tok ∧ Outer (st.budget + fs.length) fs st.result pre ∧ NumPre tok n
  | .string false held e, fs => ∃ pre tok, cs = pre ++ '"' :: tok ∧
      Outer (st.budget + fs.length) fs st.result pre ∧ StrPre tok held e
  | .string true held e, .table ms keys _ :: fs => ∃ pre t₀ tok, cs = pre ++ t₀ ++ '"' :: tok ∧
      Outer (st.budget + fs.length + 1) fs st.result pre ∧ MembersOk (st.budget + fs.length + 1) fs.length ms ∧
      KeyMem keys (ms.map (·.1)) ∧ KeyPos ms t₀ ∧ StrPre tok held e
  | .key, .table ms keys _ :: fs => ∃ pre t₀, cs = pre ++ t₀ ∧
      Outer (st.budget + fs.length + 1) fs st.result pre ∧ MembersOk (st.budget + fs.length + 1) fs.length ms ∧
      KeyMem keys (ms.map (·.1)) ∧ KeyPos ms t₀
  | .colon, .table ms keys key :: fs => ∃ pre t₀, cs = pre ++ t₀ ∧
      Outer (st.budget + fs.length + 1) fs st.result pre ∧ MembersOk (st.budget + fs.length + 1) fs.length ms ∧
      key ∉ ms.map (·.1) ∧ KeyMem keys (key :: ms.map (·.1)) ∧ ColonPos ms key t₀
  | .after, [] => ∃ a vt v b, cs = a ++ vt ++ b ∧ st.result = some v ∧ Ws a ∧ Val vt v ∧ Ws b ∧
      v.depth ≤ st.budget
  | .after, .array items :: fs => ∃ pre t₀, cs = pre ++ t₀ ∧
      Outer (st.budget + fs.length + 1) fs st.result pre ∧ ItemsOk (st.budget + fs.length + 1) fs.length items ∧
      ItemsAfter items t₀
  | .after, .table ms keys _ :: fs => ∃ pre t₀, cs = pre ++ t₀ ∧
      Outer (st.budget + fs.length + 1) fs st.result pre ∧ MembersOk (st.budget + fs.length + 1) fs.length ms ∧
      KeyMem keys (ms.map (·.1)) ∧ PairsAfter ms t₀
  | _, _ => False

private theorem outer_cast {B B' : Nat} {fs : List Frame} {r : Option Value} {t : List Char}
    (h : Outer B fs r t) (e : B = B') : Outer B' fs r t := e ▸ h

private theorem elements_snoc : ∀ {es : List Char} {xs : List Value}, Elements es xs →
    ∀ {b c vt : List Char} {v : Value},
    Ws b → Ws c → Val vt v → Elements (es ++ b ++ ',' :: c ++ vt) (xs ++ [v])
  | _, _, .last hx, _, _, _, _, hb, hc, hv => .cons hx hb hc (.last hv)
  | _, _, .cons (cs := cs) (a := a) (b := b') (rest := rest) hx ha hb' hr, b, c, vt, v, hb, hc, hv => by
    have := Elements.cons hx ha hb' (elements_snoc hr hb hc hv)
    simpa [List.append_assoc] using this

private theorem pairs_snoc : ∀ {mt : List Char} {ms : List (String × Value)}, Pairs mt ms →
    ∀ {c d k a b vt : List Char} {key : String} {v : Value}, Ws c → Ws d → Str k key → Ws a →
      Ws b → Val vt v → Pairs (mt ++ c ++ ',' :: d ++ k ++ a ++ ':' :: b ++ vt) (ms ++ [(key, v)])
  | _, _, .last hk' ha' hb' hv', _, _, _, _, _, _, _, _, hc, hd, hk, ha, hb, hv => by
    have := Pairs.cons hk' ha' hb' hv' hc hd (.last hk ha hb hv)
    simpa [List.append_assoc] using this
  | _, _, .cons hk' ha' hb' hv' hc' hd' hr, _, _, _, _, _, _, _, _, hc, hd, hk, ha, hb, hv => by
    have := Pairs.cons hk' ha' hb' hv' hc' hd' (pairs_snoc hr hc hd hk ha hb hv)
    simpa [List.append_assoc] using this

private theorem elements_ne_nil {es : List Char} {xs : List Value} (h : Elements es xs) :
    xs ≠ [] := by
  cases h <;> simp

private theorem pairs_ne_nil {mt : List Char} {ms : List (String × Value)}
    (h : Pairs mt ms) : ms ≠ [] := by
  cases h <;> simp

private theorem keyed_cons {ms : List (String × Value)} {key : String} (v : Value)
    (h : (ms.reverse.map (·.1)).Nodup) (hf : key ∉ ms.map (·.1)) : (((key, v) :: ms).reverse.map (·.1)).Nodup := by
  simp only [List.reverse_cons, List.map_append, List.map_reverse, List.map_cons, List.map_nil] at h ⊢
  rw [List.nodup_append]
  refine ⟨h, by simp, fun a ha b hb e => ?_⟩
  simp only [List.mem_singleton] at hb
  subst hb e
  exact hf (List.mem_reverse.mp ha)

private theorem itemPos_gap {items : List Value} {t : List Char} (h : ItemPos items t) {c : Char}
    (hc : gap c = true) : ItemPos items (t ++ [c]) := by
  rcases h with ⟨rfl, a, rfl, ha⟩ | ⟨a, es, b, c', rfl, ha, he, hb, hc'⟩
  · exact Or.inl ⟨rfl, a ++ [c], by simp, gap_snoc ha hc⟩
  · exact Or.inr ⟨a, es, b, c' ++ [c], by simp, ha, he, hb, gap_snoc hc' hc⟩

private theorem keyPos_gap {ms : List (String × Value)} {t : List Char} (h : KeyPos ms t)
    {c : Char} (hc : gap c = true) : KeyPos ms (t ++ [c]) := by
  rcases h with ⟨rfl, a, rfl, ha⟩ | ⟨a, mt, b, c', rfl, ha, hm, hb, hc'⟩
  · exact Or.inl ⟨rfl, a ++ [c], by simp, gap_snoc ha hc⟩
  · exact Or.inr ⟨a, mt, b, c' ++ [c], by simp, ha, hm, hb, gap_snoc hc' hc⟩

private theorem memberPos_gap {ms : List (String × Value)} {key : String} {t : List Char}
    (h : MemberPos ms key t) {c : Char} (hc : gap c = true) : MemberPos ms key (t ++ [c]) := by
  obtain ⟨t₀, c', rfl, hcol, hc'⟩ := h
  exact ⟨t₀, c' ++ [c], by simp, hcol, gap_snoc hc' hc⟩

private theorem outer_gap {b : Nat} {fs : List Frame} {r : Option Value} {t : List Char}
    (h : Outer b fs r t) {c : Char} (hc : gap c = true) : Outer b fs r (t ++ [c]) := by
  cases fs with
  | nil => exact ⟨h.1, gap_snoc h.2 hc⟩
  | cons f fs =>
    cases f with
    | array items =>
      obtain ⟨t₁, t₂, rfl, ho, hok, hpos⟩ := h
      exact ⟨t₁, t₂ ++ [c], by simp, ho, hok, itemPos_gap hpos hc⟩
    | table ms keys key =>
      obtain ⟨t₁, t₂, rfl, ho, hok, hnk, hk, hpos⟩ := h
      exact ⟨t₁, t₂ ++ [c], by simp, ho, hok, hnk, hk, memberPos_gap hpos hc⟩

private theorem deliver_inv {b : Nat} {fs : List Frame} {r : Option Value} {pre : List Char}
    (h : Outer (b + fs.length) fs r pre) {vt : List Char} {v : Value} (hv : Val vt v) (hd : v.depth ≤ b)
    (m : Mode) : Inv (pre ++ vt) (deliver ⟨b, fs, r, m⟩ v) := by
  cases fs with
  | nil =>
    obtain ⟨hr, hp⟩ := h
    subst hr
    exact ⟨pre, vt, v, [], by simp, rfl, hp, hv, gap_nil, by simpa using hd⟩
  | cons f fs =>
  cases f with
  | array items =>
    obtain ⟨t₁, t₂, rfl, ho, hok, hpos⟩ := h
    refine ⟨t₁, t₂ ++ vt, by simp, ho, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [budget_deliver]
        omega
      · exact hok x hx
    · rcases hpos with ⟨rfl, a, rfl, ha⟩ | ⟨a, es, b', c, rfl, ha, he, hb, hc⟩
      · exact ⟨a, vt, [], by simp, ha, by simpa using Elements.last hv, gap_nil⟩
      · exact ⟨a, es ++ b' ++ ',' :: c ++ vt, [], by simp, ha, by simpa using elements_snoc he hb hc hv, gap_nil⟩
  | table ms keys key =>
    obtain ⟨t₁, t₂, rfl, ho, ⟨hdep, hnd⟩, hnk, hk, hpos⟩ := h
    refine ⟨t₁, t₂ ++ vt, by simp, ho, ⟨?_, keyed_cons v hnd hnk⟩, by simpa using hk, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [budget_deliver]
        omega
      · exact hdep x hx
    · obtain ⟨t₀, c, rfl, ⟨t₀', k, b', rfl, hkp, hks, hb'⟩, hc⟩ := hpos
      rcases hkp with ⟨rfl, a, rfl, ha⟩ | ⟨a, mt, b'', c'', rfl, ha, hm, hb'', hc''⟩
      · exact ⟨a, k ++ b' ++ ':' :: c ++ vt, [], by simp, ha,
          by simpa using Pairs.last hks hb' hc hv, gap_nil⟩
      · exact ⟨a, mt ++ b'' ++ ',' :: c'' ++ k ++ b' ++ ':' :: c ++ vt, [], by simp, ha,
          by simpa using pairs_snoc hm hb'' hc'' hks hb' hc hv, gap_nil⟩

private theorem deliver_inv' {b : Nat} {fs : List Frame} {r : Option Value} {pre t : List Char}
    (h : Outer (b + fs.length) fs r pre) {v : Value} (hv : Val t v) (hd : v.depth ≤ b) (m : Mode)
    {cs : List Char} (hcs : cs = pre ++ t) : Inv cs (deliver ⟨b, fs, r, m⟩ v) := by
  subst hcs
  exact deliver_inv h hv hd m

private theorem inv_after_gap {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value}
    {c : Char} (h : Inv cs ⟨b, fs, r, .after⟩) (hc : gap c = true) : Inv (cs ++ [c]) ⟨b, fs, r, .after⟩ := by
  cases fs with
  | nil =>
    obtain ⟨a, vt, v, w, rfl, hr, ha, hv, hw, hd⟩ := h
    exact ⟨a, vt, v, w ++ [c], by simp, hr, ha, hv, gap_snoc hw hc, hd⟩
  | cons f fs =>
    cases f with
    | array items =>
      obtain ⟨pre, t₀, rfl, ho, hok, a, es, b', rfl, ha, he, hb'⟩ := h
      exact ⟨pre, '[' :: a ++ es ++ (b' ++ [c]), by simp, ho, hok, a, es, b' ++ [c], rfl, ha, he, gap_snoc hb' hc⟩
    | table ms keys key =>
      obtain ⟨pre, t₀, rfl, ho, hok, hk, a, mt, b', rfl, ha, hm, hb'⟩ := h
      exact ⟨pre, '{' :: a ++ mt ++ (b' ++ [c]), by simp, ho, hok, hk, a, mt, b' ++ [c], rfl, ha, hm,
        gap_snoc hb' hc⟩

private theorem inv_after_comma_array {cs : List Char} {b : Nat} {items : List Value}
    {fs : List Frame} {r : Option Value} (h : Inv cs ⟨b, .array items :: fs, r, .after⟩) :
    Inv (cs ++ [',']) ⟨b, .array items :: fs, r, .value⟩ := by
  obtain ⟨pre, t₀, rfl, ho, hok, a, es, b', rfl, ha, he, hb'⟩ := h
  exact ⟨pre, '[' :: a ++ es ++ b' ++ [','], by simp, ho, hok, Or.inr ⟨a, es, b', [], rfl, ha, he, hb', gap_nil⟩⟩

private theorem inv_after_comma_table {cs : List Char} {b : Nat} {ms : List (String × Value)}
    {keys : Std.TreeSet String compare} {key : String} {fs : List Frame} {r : Option Value}
    (h : Inv cs ⟨b, .table ms keys key :: fs, r, .after⟩) :
    Inv (cs ++ [',']) ⟨b, .table ms keys key :: fs, r, .key⟩ := by
  obtain ⟨pre, t₀, rfl, ho, hok, hk, a, mt, b', rfl, ha, hm, hb'⟩ := h
  exact ⟨pre, '{' :: a ++ mt ++ b' ++ [','], by simp, ho, hok, hk, Or.inr ⟨a, mt, b', [], rfl, ha, hm, hb', gap_nil⟩⟩

private theorem inv_close_array {cs : List Char} {b : Nat} {items : List Value} {fs : List Frame}
    {r : Option Value} (h : Inv cs ⟨b, .array items :: fs, r, .after⟩) (m : Mode) :
    Inv (cs ++ [']']) (deliver ⟨b + 1, fs, r, m⟩ (.array items.reverse.toArray)) := by
  dsimp only [Inv] at h
  obtain ⟨pre, t₀, rfl, ho, hok, a, es, b', rfl, ha, he, hb'⟩ := h
  refine deliver_inv' (by rwa [Nat.add_right_comm]) (Val.array ha he hb') ?_ m (by simp)
  rw [depth_array]
  have := itemsDepth_le (d := b) (xs := items.reverse) fun x hx => by have := hok x (List.mem_reverse.mp hx); omega
  simp
  omega

private theorem inv_close_table {cs : List Char} {b : Nat} {ms : List (String × Value)}
    {keys : Std.TreeSet String compare} {key : String} {fs : List Frame} {r : Option Value}
    (h : Inv cs ⟨b, .table ms keys key :: fs, r, .after⟩) (m : Mode) :
    Inv (cs ++ ['}'])
      (deliver ⟨b + 1, fs, r, m⟩ (.table (tableOfReversed ms))) := by
  rw [tableOfReversed_eq]
  dsimp only [Inv] at h
  obtain ⟨pre, t₀, rfl, ho, ⟨hdep, hnd⟩, hk, a, mt, b', rfl, ha, hm, hb'⟩ := h
  have hsorted := Members.toList_ofSorted_none (sortMembers_lt hnd)
  refine deliver_inv' (by rwa [Nat.add_right_comm])
    (Val.table ha hm hb' (by rw [hsorted]; exact sortMembers_perm _)) ?_ m (by simp)
  rw [depth_table]
  have := Members.depth_le _ (n := b) fun x hx => by
    rw [hsorted] at hx
    have := hdep x (List.mem_reverse.mp ((sortMembers_perm _).subset hx))
    omega
  simp
  omega

private theorem after_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char}
    {st' : State} (h : Inv cs ⟨b, fs, r, .after⟩) (hs : stepAfter ⟨b, fs, r, .after⟩ c = some st') :
    Inv (cs ++ [c]) st' := by
  by_cases hc : gap c = true
  · simp [stepAfter, hc] at hs
    subst hs
    exact inv_after_gap h hc
  · cases fs with
    | nil => simp [stepAfter, hc] at hs
    | cons f fs =>
      cases f with
      | array items =>
        by_cases h1 : c = ','
        · subst h1
          simp [stepAfter] at hs
          subst hs
          exact inv_after_comma_array h
        · by_cases h2 : c = ']'
          · subst h2
            simp [stepAfter, closeArray] at hs
            subst hs
            exact inv_close_array h .after
          · simp [stepAfter, hc, h1, h2] at hs
      | table ms keys key =>
        by_cases h1 : c = ','
        · subst h1
          simp [stepAfter] at hs
          subst hs
          exact inv_after_comma_table h
        · by_cases h2 : c = '}'
          · subst h2
            simp [stepAfter, closeTable] at hs
            subst hs
            exact inv_close_table h .after
          · simp [stepAfter, hc, h1, h2] at hs

private theorem val_word (w : Word) : Val w.chars w.value := by
  cases w
  · exact .null
  · exact .true
  · exact .false

private theorem depth_word (w : Word) : w.value.depth = 0 := by cases w <;> rfl

private theorem itemsOk_nil {b n : Nat} : ItemsOk b n [] := fun _ hx => by cases hx

private theorem membersOk_nil {b n : Nat} : MembersOk b n [] := ⟨by simp, List.nodup_nil⟩

private theorem literal_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {w : Word}
    {k : Nat} {c : Char} {st' : State} (h : Inv cs ⟨b, fs, r, .literal w k⟩)
    (hs : stepLiteral ⟨b, fs, r, .literal w k⟩ w k c = some st') : Inv (cs ++ [c]) st' := by
  obtain ⟨pre, rfl, hk0, hk, ho⟩ := h
  unfold stepLiteral at hs
  split at hs
  · rename_i ch hch
    have htake : w.chars.take k ++ [ch] = w.chars.take (k + 1) := by
      rw [List.take_add_one, hch]
      rfl
    split at hs
    · rename_i hc
      subst hc
      split at hs
      · rename_i hlen
        cases hs
        refine deliver_inv' ho (val_word w) (by rw [depth_word]; simp) _ ?_
        rw [List.append_assoc, htake, List.take_of_length_le (by omega)]
      · rename_i hlen
        cases hs
        exact ⟨pre, by rw [List.append_assoc, htake], by omega, by omega, ho⟩
    · cases hs
  · cases hs

private theorem value_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char}
    {st' : State} (h : Outer (b + fs.length) fs r cs) (hs : stepValue ⟨b, fs, r, .value⟩ c = some st') :
    Inv (cs ++ [c]) st' := by
  unfold stepValue at hs
  split at hs
  · rename_i hc
    cases hs
    exact outer_gap h hc
  · split at hs
    · rename_i _ hc
      subst hc
      split at hs
      · rename_i fs' heq
        simp only at heq
        subst heq
        simp only [closeArray, Option.some.injEq] at hs
        subst hs
        obtain ⟨t₁, t₂, rfl, ho, -, hpos⟩ := h
        rcases hpos with ⟨-, a, rfl, ha⟩ | ⟨a, es, b', c', -, -, he, -, -⟩
        · refine deliver_inv' (outer_cast ho (by simp only [List.length_cons]; omega)) (Val.emptyArray ha)
            (by rw [depth_array]; simp [itemsDepth]) _ (by simp)
        · exact absurd rfl (elements_ne_nil he)
      · cases hs
    · unfold startValue at hs
      by_cases h1 : c = 'n'
      · subst h1
        simp at hs
        subst hs
        exact ⟨cs, by simp [Word.chars], by decide, by decide, h⟩
      by_cases h2 : c = 't'
      · subst h2
        simp at hs
        subst hs
        exact ⟨cs, by simp [Word.chars], by decide, by decide, h⟩
      by_cases h3 : c = 'f'
      · subst h3
        simp at hs
        subst hs
        exact ⟨cs, by simp [Word.chars], by decide, by decide, h⟩
      by_cases h4 : c = '"'
      · subst h4
        simp at hs
        subst hs
        exact ⟨cs, [], rfl, h, strPre_start⟩
      by_cases h5 : c = '['
      · subst h5
        simp [openFrame] at hs
        obtain ⟨hlt, rfl⟩ := hs
        exact ⟨cs, ['['], rfl, outer_cast h (by simp only [List.length_cons]; omega), itemsOk_nil,
          Or.inl ⟨rfl, [], rfl, gap_nil⟩⟩
      by_cases h6 : c = '{'
      · subst h6
        simp [openFrame] at hs
        obtain ⟨hlt, rfl⟩ := hs
        exact ⟨cs, ['{'], rfl, outer_cast h (by simp only; omega), membersOk_nil, keyMem_empty,
          Or.inl ⟨rfl, [], rfl, gap_nil⟩⟩
      simp only [h1, h2, h3, h4, h5, h6, ite_false, Option.map_eq_some_iff] at hs
      obtain ⟨n, hn, rfl⟩ := hs
      exact ⟨cs, [c], rfl, h, numPre_start hn⟩

private theorem key_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char}
    {st' : State} (h : Inv cs ⟨b, fs, r, .key⟩) (hs : stepKey ⟨b, fs, r, .key⟩ c = some st') :
    Inv (cs ++ [c]) st' := by
  match fs, h with
  | .table ms keys key :: fs', h =>
    obtain ⟨pre, t₀, rfl, ho, hok, hk, hkp⟩ := h
    unfold stepKey at hs
    split at hs
    · rename_i hc
      cases hs
      exact ⟨pre, t₀ ++ [c], by simp, ho, hok, hk, keyPos_gap hkp hc⟩
    · split at hs
      · rename_i _ hc
        subst hc
        cases hs
        exact ⟨pre, t₀, [], by simp, ho, hok, hk, hkp, strPre_start⟩
      · split at hs
        · rename_i _ _ hc
          subst hc
          split at hs
          · rename_i fs'' heq
            simp only [List.cons.injEq, Frame.table.injEq] at heq
            obtain ⟨⟨rfl, -, -⟩, rfl⟩ := heq
            simp only [closeTable, Option.some.injEq] at hs
            subst hs
            rcases hkp with ⟨-, a, rfl, ha⟩ | ⟨a, mt, b', c', -, -, hm, -, -⟩
            · have e : Value.table (tableOfReversed []) = .table .nil := rfl
              rw [e]
              exact deliver_inv' (outer_cast ho (by dsimp only; omega)) (Val.emptyTable ha)
                (by rw [depth_table]; simp [membersDepth]) _ (by simp)
            · exact absurd rfl (pairs_ne_nil hm)
          · cases hs
        · cases hs

private theorem colon_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char}
    {st' : State} (h : Inv cs ⟨b, fs, r, .colon⟩) (hs : stepColon ⟨b, fs, r, .colon⟩ c = some st') :
    Inv (cs ++ [c]) st' := by
  match fs, h with
  | .table ms keys key :: fs', h =>
    obtain ⟨pre, t₀, rfl, ho, hok, hnk, hk, t₁, k, b', rfl, hkp, hks, hb'⟩ := h
    unfold stepColon at hs
    split at hs
    · rename_i hc
      cases hs
      exact ⟨pre, t₁ ++ k ++ (b' ++ [c]), by simp, ho, hok, hnk, hk, t₁, k, b' ++ [c], rfl, hkp, hks,
        gap_snoc hb' hc⟩
    · split at hs
      · rename_i _ hc
        subst hc
        cases hs
        exact ⟨pre, t₁ ++ k ++ b' ++ [':'], by simp, ho, hok, hnk, hk, t₁ ++ k ++ b', [], by simp,
          ⟨t₁, k, b', rfl, hkp, hks, hb'⟩, gap_nil⟩
      · cases hs

private theorem string_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value}
    {key : Bool} {held : String} {e : Escape} {c : Char} {st' : State}
    (h : Inv cs ⟨b, fs, r, .string key held e⟩)
    (hs : stepString ⟨b, fs, r, .string key held e⟩ key held e c = some st') : Inv (cs ++ [c]) st' := by
  have cont : ∀ {held' : String} {e' : Escape}, (e = .none → c ≠ '"') → strChar held e c = some (held', e') →
      st' = ⟨b, fs, r, .string key held' e'⟩ → Inv (cs ++ [c]) st' := by
    intro held' e' hq hstr hst
    subst hst
    cases key with
    | false =>
      obtain ⟨pre, tok, rfl, ho, hp⟩ := h
      exact ⟨pre, tok ++ [c], by simp, ho, strPre_step hp hq hstr⟩
    | true =>
      cases fs with
      | nil => exact absurd h id
      | cons f fs' =>
        cases f with
        | array items => exact absurd h id
        | table ms keys pk =>
          obtain ⟨pre, t₀, tok, rfl, ho, hok, hk, hkp, hp⟩ := h
          exact ⟨pre, t₀, tok ++ [c], by simp, ho, hok, hk, hkp, strPre_step hp hq hstr⟩
  have viaStep : (e = .none → c ≠ '"') →
      (strChar held e c).map (fun p => (⟨b, fs, r, .string key p.1 p.2⟩ : State)) = some st' →
        Inv (cs ++ [c]) st' := by
    intro hq hm
    cases hstr : strChar held e c with
    | none => simp [hstr] at hm
    | some p =>
      obtain ⟨h₁, e₁⟩ := p
      simp [hstr] at hm
      exact cont hq hstr hm.symm
  cases e with
  | none =>
    simp only [stepString, strStep] at hs
    split at hs
    · rename_i hc
      subst hc
      cases key with
      | false =>
        simp only [closeString, Bool.false_eq_true, ite_false, Option.some.injEq] at hs
        subst hs
        obtain ⟨pre, tok, rfl, ho, hp⟩ := h
        exact deliver_inv' ho (Val.string (str_close hp)) (by simp [Value.depth]) _ (by simp)
      | true =>
        cases fs with
        | nil => exact absurd h id
        | cons f fs' =>
        cases f with
        | array items => exact absurd h id
        | table ms keys pk =>
          obtain ⟨pre, t₀, tok, rfl, ho, hok, hk, hkp, hp⟩ := h
          simp only [closeString, ite_true, closeKey, Option.map_eq_some_iff] at hs
          obtain ⟨keys', ha, rfl⟩ := hs
          obtain ⟨hf, hk'⟩ := addKey_some hk ha
          exact ⟨pre, t₀ ++ ('"' :: tok ++ ['"']), by simp, ho, hok, hf, hk', t₀, '"' :: tok ++ ['"'], [],
            by simp, hkp, str_close hp, gap_nil⟩
    · rename_i hc
      exact viaStep (fun _ => hc) hs
  | _ => exact viaStep (fun h => by cases h) hs

private theorem after_inv' {cs : List Char} {st st' : State} {c : Char} (hm : st.mode = .after) (h : Inv cs st)
    (hs : stepAfter st c = some st') : Inv (cs ++ [c]) st' := by
  rcases st with ⟨b, fs, r, m⟩
  simp only at hm
  subst hm
  exact after_inv h hs

private theorem number_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value}
    {n : Num} {c : Char} {st' : State} (h : Inv cs ⟨b, fs, r, .number n⟩)
    (hs : stepNumber ⟨b, fs, r, .number n⟩ n c = some st') : Inv (cs ++ [c]) st' := by
  obtain ⟨pre, tok, rfl, ho, hp⟩ := h
  unfold stepNumber at hs
  split at hs
  · obtain ⟨n', hn, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨pre, tok ++ [c], by simp, ho, numPre_step hp hn⟩
  · cases hv : n.value? with
    | none => rw [hv] at hs; cases hs
    | some v =>
      rw [hv, Option.bind_some] at hs
      have hnum := numPre_value hp hv
      have hd := deliver_inv ho (Val.number hnum) (by rw [depth_number hnum]; simp) (.number n)
      exact after_inv' (mode_deliver _ _) hd hs

private theorem step_inv {cs : List Char} {st st' : State} {c : Char} (h : Inv cs st) (hs : step st c = some st') :
    Inv (cs ++ [c]) st' := by
  rcases st with ⟨b, fs, r, m⟩
  cases m with
  | value => exact value_inv h hs
  | key => exact key_inv h hs
  | colon => exact colon_inv h hs
  | after => exact after_inv h hs
  | literal w k => exact literal_inv h hs
  | number n => exact number_inv h hs
  | string key held e => exact string_inv h hs

theorem run_inv : ∀ {cs pre : List Char} {st st' : State}, Inv pre st → run st cs = some st' →
    Inv (pre ++ cs) st'
  | [], pre, st, st', h, hr => by
    simp at hr
    subst hr
    simpa using h
  | c :: cs, pre, st, st', h, hr => by
    rw [run_cons] at hr
    cases hs : step st c with
    | none => simp [hs] at hr
    | some st₁ =>
      rw [hs] at hr
      have := run_inv (step_inv h hs) hr
      simpa using this

@[expose] def Bound (st : State) : Nat := st.budget + st.frames.length

private theorem bound_closeArray {st st' : State} (h : closeArray st = some st') : Bound st' = Bound st := by
  unfold closeArray at h
  split at h
  · rename_i items fs hf
    cases h
    simp only [Bound, budget_deliver, length_deliver, hf, List.length_cons]
    omega
  · cases h

private theorem bound_closeTable {st st' : State} (h : closeTable st = some st') : Bound st' = Bound st := by
  unfold closeTable at h
  split at h
  · rename_i ms keys key fs hf
    cases h
    simp only [Bound, budget_deliver, length_deliver, hf, List.length_cons]
    omega
  · cases h

private theorem bound_stepAfter {st st' : State} {c : Char} (h : stepAfter st c = some st') : Bound st' = Bound st := by
  unfold stepAfter at h
  split at h
  · cases h
    rfl
  · split at h
    · cases h
    · split at h
      · cases h
        rfl
      · split at h
        · exact bound_closeArray h
        · cases h
    · split at h
      · cases h
        rfl
      · split at h
        · exact bound_closeTable h
        · cases h

private theorem bound_openFrame {st st' : State} {f : Frame} {m : Mode} (h : openFrame st f m = some st') :
    Bound st' = Bound st := by
  unfold openFrame at h
  split at h
  · rename_i hlt
    cases h
    simp only [Bound, List.length_cons]
    omega
  · cases h

private theorem bound_startValue {st st' : State} {c : Char} (h : startValue st c = some st') :
    Bound st' = Bound st := by
  unfold startValue at h
  repeat' split at h
  all_goals first
    | (cases h; rfl)
    | exact bound_openFrame h
    | (obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl)

private theorem bound_stepValue {st st' : State} {c : Char} (h : stepValue st c = some st') : Bound st' = Bound st := by
  unfold stepValue at h
  split at h
  · cases h
    rfl
  · split at h
    · split at h
      · exact bound_closeArray h
      · cases h
    · exact bound_startValue h

private theorem bound_stepKey {st st' : State} {c : Char} (h : stepKey st c = some st') : Bound st' = Bound st := by
  unfold stepKey at h
  repeat' split at h
  all_goals first | (cases h; rfl) | exact bound_closeTable h | cases h

private theorem bound_stepColon {st st' : State} {c : Char} (h : stepColon st c = some st') : Bound st' = Bound st := by
  unfold stepColon at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

private theorem bound_stepLiteral {st st' : State} {w : Word} {k : Nat} {c : Char}
    (h : stepLiteral st w k c = some st') : Bound st' = Bound st := by
  unfold stepLiteral at h
  repeat' split at h
  all_goals first | (cases h; simp [Bound]) | (cases h; rfl) | cases h

private theorem bound_closeString {st st' : State} {key : Bool} {held : String}
    (h : closeString st key held = some st') : Bound st' = Bound st := by
  unfold closeString at h
  split at h
  · unfold closeKey at h
    split at h
    · rename_i ms keys k fs hf
      obtain ⟨keys', -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [Bound, hf]
    · cases h
  · cases h
    simp [Bound]

private theorem bound_stepString {st st' : State} {key : Bool} {held : String} {e : Escape} {c : Char}
    (h : stepString st key held e c = some st') : Bound st' = Bound st := by
  have hn : ∀ {x : Option (String × Escape)},
      x.map (fun p => ({ st with mode := .string key p.1 p.2 } : State)) = some st' → Bound st' = Bound st := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp hx
    rfl
  unfold stepString strStep at h
  cases e
  all_goals simp only at h
  · split at h
    · exact bound_closeString h
    · exact hn h
  all_goals exact hn h

private theorem bound_stepNumber {st st' : State} {n : Num} {c : Char} (h : stepNumber st n c = some st') :
    Bound st' = Bound st := by
  unfold stepNumber at h
  split at h
  · obtain ⟨n', -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · cases hv : n.value? with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv, Option.bind_some] at h
      have := bound_stepAfter h
      simpa [Bound] using this

private theorem step_bound {st st' : State} {c : Char} (hs : step st c = some st') : Bound st' = Bound st := by
  unfold step at hs
  split at hs
  · exact bound_stepValue hs
  · exact bound_stepKey hs
  · exact bound_stepColon hs
  · exact bound_stepAfter hs
  · exact bound_stepLiteral hs
  · exact bound_stepNumber hs
  · exact bound_stepString hs

theorem run_bound : ∀ {cs : List Char} {st st' : State}, run st cs = some st' → Bound st' = Bound st
  | [], st, st', h => by
    simp at h
    subst h
    rfl
  | c :: cs, st, st', h => by
    rw [run_cons] at h
    cases hs : step st c with
    | none => simp [hs] at h
    | some st₁ =>
      rw [hs] at h
      rw [run_bound h, step_bound hs]

private theorem finish_frames {st : State} {v : Value} (h : finish st = some v) : st.frames = [] := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs =>
    exfalso
    cases m with
    | number n =>
      simp only [finish, flush] at h
      cases hv : n.value? with
      | none => simp [hv] at h
      | some w => cases f <;> simp [hv, deliver, done] at h
    | _ => cases f <;> simp [finish, flush, done] at h

private theorem finish_inv {cs : List Char} {st : State} {v : Value} (h : Inv cs st) (hf : finish st = some v) :
    Strict cs v ∧ v.depth ≤ st.budget := by
  rcases st with ⟨b, fs, r, m⟩
  cases m with
  | after =>
    cases fs with
    | nil =>
      obtain ⟨a, vt, v', w, rfl, hr, ha, hv, hw, hd⟩ := h
      simp only at hr hd
      simp [finish, flush, done, hr] at hf
      subst hf
      exact ⟨⟨a, vt, w, rfl, ha, hv, hw⟩, hd⟩
    | cons f fs => cases f <;> simp [finish, flush, done] at hf
  | number n =>
    simp only [finish, flush] at hf
    cases hv : n.value? with
    | none => simp [hv] at hf
    | some w =>
      rw [hv] at hf
      obtain ⟨pre, tok, rfl, ho, hp⟩ := h
      have hnum := numPre_value hp hv
      cases fs with
      | nil =>
        obtain ⟨hr, hpre⟩ := ho
        simp [done, deliver] at hf
        subst hf
        exact ⟨⟨pre, tok, [], by simp, hpre, Val.number hnum, gap_nil⟩, by simp [depth_number hnum]⟩
      | cons f fs => cases f <;> simp [done, deliver] at hf
  | _ => simp [finish, flush, done] at hf

theorem inv_start (d : Nat) : Inv [] (start d) := ⟨rfl, gap_nil⟩

theorem finish_run (d : Nat) (cs : List Char) (v : Value) :
    ((run (start d) cs).bind finish) = some v ↔ Strict cs v ∧ v.depth ≤ d := by
  constructor
  · intro h
    cases hr : run (start d) cs with
    | none => simp [hr] at h
    | some st =>
      rw [hr] at h
      have hinv : Inv cs st := by simpa using run_inv (inv_start d) hr
      have hf : finish st = some v := by simpa using h
      have := finish_inv hinv hf
      have hb := run_bound hr
      simp only [Bound, finish_frames hf, start, List.length_nil, Nat.add_zero] at hb
      rw [hb] at this
      exact this
  · rintro ⟨ht, hd⟩
    exact text_run ht hd

private def strRun (held : String) (e : Escape) (cs : List Char) : Option (String × Escape) :=
  cs.foldlM (fun p c => strChar p.1 p.2 c) (held, e)

private theorem step_string_noquote {b : Nat} {fs : List Frame} {r : Option Value} {key : Bool} {held : String}
    {e : Escape} {c : Char} (hq : c ≠ '"') :
    step ⟨b, fs, r, .string key held e⟩ c = (strChar held e c).map fun p => ⟨b, fs, r, .string key p.1 p.2⟩ := by
  cases e <;> simp [step, stepString, strStep, hq]

private theorem run_strRun {b : Nat} {fs : List Frame} {r : Option Value} {key : Bool} :
    ∀ {ext : List Char} {held : String} {e : Escape} {held' : String} {e' : Escape}, (∀ c ∈ ext, c ≠ '"') →
      strRun held e ext = some (held', e') →
        run ⟨b, fs, r, .string key held e⟩ ext = some ⟨b, fs, r, .string key held' e'⟩
  | [], held, e, held', e', _, h => by
    simp [strRun] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | c :: ext, held, e, held', e', hq, h => by
    simp only [strRun, List.foldlM_cons] at h
    cases hs : strChar held e c with
    | none => simp [hs] at h
    | some p =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
      rw [run_cons, step_string_noquote (hq c List.mem_cons_self), hs]
      simp only [Option.map_some, Option.bind_some]
      exact run_strRun (fun x hx => hq x (List.mem_cons_of_mem _ hx)) h

private theorem strRun_plain : ∀ (n : Nat) (held : String),
    strRun held .none (List.replicate n 'a') = some (held ++ String.ofList (List.replicate n 'a'), .none)
  | 0, held => by rw [List.replicate_zero, append_ofList_nil]; rfl
  | n + 1, held => by
    have h1 : strRun held .none (List.replicate (n + 1) 'a') = strRun (held.push 'a') .none (List.replicate n 'a') := by
      simp only [strRun, List.replicate_succ, List.foldlM_cons]
      rfl
    rw [h1, strRun_plain n (held.push 'a'), push_ofList, List.replicate_succ]

private theorem strPre_close {tok : List Char} {held : String} {e : Escape} (h : StrPre tok held e) :
    ∃ ext held', (∀ c ∈ ext, c ≠ '"') ∧ strRun held e ext = some (held', .none) := by
  cases e with
  | none => exact ⟨[], held, by simp, rfl⟩
  | backslash => exact ⟨['n'], _, by decide, by simp [strRun, strChar, unescape?] <;> rfl⟩
  | unicode n code =>
    obtain ⟨t, ds, -, -, hds, hlen, hn, h2, h3⟩ := h
    have hb := hexOf_lt hds
    rw [hlen] at hb
    match n, hn, hlen, hb, h2, h3 with
    | 0, _, hlen, hb, _, _ =>
      have : code = 0 := by simp at hb; omega
      subst this
      exact ⟨['0', '0', '0', '0'], _, by decide, by simp [strRun, strChar, hexValue?] <;> rfl⟩
    | 1, _, _, hb, _, _ =>
      simp at hb
      have k1 : ¬(220 ≤ code * 16 ∧ code * 16 ≤ 223) := by omega
      have k2 : ¬(55296 ≤ code * 16 * 16 * 16 ∧ code * 16 * 16 * 16 < 56320) := by omega
      exact ⟨['0', '0', '0'], _, by decide, by simp [strRun, strChar, hexValue?, k1, k2] <;> rfl⟩
    | 2, _, _, hb, h2, _ =>
      simp at hb
      have k0 := h2 rfl
      by_cases hh : 55296 ≤ code * 16 * 16 ∧ code * 16 * 16 < 56320
      · exact ⟨['0', '0', '\\', 'u', 'd', 'c', '0', '0'], _, by decide,
          by simp [strRun, strChar, hexValue?, hh] <;> rfl⟩
      · exact ⟨['0', '0'], _, by decide, by simp [strRun, strChar, hexValue?, hh] <;> rfl⟩
    | 3, _, _, hb, _, h3 =>
      simp at hb
      have k0 := h3 rfl
      by_cases hh : 55296 ≤ code * 16 ∧ code * 16 < 56320
      · exact ⟨['0', '\\', 'u', 'd', 'c', '0', '0'], _, by decide, by simp [strRun, strChar, hexValue?, hh] <;> rfl⟩
      · exact ⟨['0'], _, by decide, by simp [strRun, strChar, hexValue?, hh] <;> rfl⟩
  | high h =>
    exact ⟨['\\', 'u', 'd', 'c', '0', '0'], _, by decide, by simp [strRun, strChar, hexValue?] <;> rfl⟩
  | highBackslash h =>
    exact ⟨['u', 'd', 'c', '0', '0'], _, by decide, by simp [strRun, strChar, hexValue?] <;> rfl⟩
  | low h n code =>
    obtain ⟨t, ds, ds', -, -, -, -, -, -, hds', hlen', hn, q1, q2, q3⟩ := h
    have hb := hexOf_lt hds'
    rw [hlen'] at hb
    match n, hn, hb, q1, q2, q3 with
    | 0, _, hb, _, _, _ =>
      have : code = 0 := by simp at hb; omega
      subst this
      exact ⟨['d', 'c', '0', '0'], _, by decide, by simp [strRun, strChar, hexValue?] <;> rfl⟩
    | 1, _, _, q1, _, _ =>
      have := q1 rfl
      subst this
      exact ⟨['c', '0', '0'], _, by decide, by simp [strRun, strChar, hexValue?] <;> rfl⟩
    | 2, _, _, _, _, _ =>
      exact ⟨['0', '0'], _, by decide, by simp [strRun, strChar, hexValue?] <;> rfl⟩
    | 3, _, hb, _, _, q3 =>
      have k := q3 rfl
      exact ⟨['0'], _, by decide, by simp [strRun, strChar, hexValue?] <;> rfl⟩

private theorem le_sum_length : ∀ {ks : List String} {s : String}, s ∈ ks → s.length ≤ (ks.map String.length).sum
  | k :: ks, s, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := le_sum_length h
      simp
      omega

private theorem exists_fresh (ks : List String) (p : List Char) : ∃ n, String.ofList
    (p ++ List.replicate n 'a') ∉ ks := by
  refine ⟨(ks.map String.length).sum + 1, fun hm => ?_⟩
  have h1 := le_sum_length hm
  rw [String.length_ofList] at h1
  simp at h1
  omega

private theorem key_complete {b : Nat} {ms : List (String × Value)} {keys : Std.TreeSet String compare}
    {pk : String} {fs : List Frame} {r : Option Value} {tok : List Char} {held : String} {e : Escape}
    (h : StrPre tok held e) (hk : KeyMem keys (ms.map (·.1))) :
    ∃ w keys' s, run ⟨b, .table ms keys pk :: fs, r, .string true held e⟩ w =
      some ⟨b, .table ms keys' s :: fs, r, .colon⟩ := by
  obtain ⟨ext, held', hq, hs⟩ := strPre_close h
  obtain ⟨n, hn⟩ := exists_fresh (ms.map (·.1)) held'.toList
  have he : held' ++ String.ofList (List.replicate n 'a') = String.ofList (held'.toList ++ List.replicate n 'a') :=
    String.toList_inj.mp (by simp)
  obtain ⟨keys', ha, -⟩ := addKey_fresh (s := held' ++ String.ofList (List.replicate n 'a')) hk (by rw [he]; exact hn)
  have h1 := run_strRun (b := b) (fs := .table ms keys pk :: fs) (r := r) (key := true)
    (ext := List.replicate n 'a') (fun c hc => by simp at hc; rw [hc.2]; decide) (strRun_plain n held')
  refine ⟨ext ++ (List.replicate n 'a' ++ ['"']), keys', held' ++ String.ofList (List.replicate n 'a'), ?_⟩
  rw [run_append, run_strRun hq hs, Option.bind_some, run_append, h1]
  simp only [Option.bind_some, run_cons, step, stepString, strStep, ite_true, closeString, closeKey, ha,
    Option.map_some, run_nil]

private theorem str_complete {b : Nat} {fs : List Frame} {r : Option Value} {tok : List Char} {held : String}
    {e : Escape} (h : StrPre tok held e) :
    ∃ w held', run ⟨b, fs, r, .string false held e⟩ w = some ⟨b, fs, r, .string false held' .none⟩ := by
  obtain ⟨ext, held', hq, hs⟩ := strPre_close h
  exact ⟨ext, held', run_strRun hq hs⟩

private theorem num_zero {n : Num} (hc : canEnd n.phase = false) :
    ∃ n', n.step '0' = some n' ∧ canEnd n'.phase = true := by
  unfold Num.step
  cases hp : n.phase <;> simp [hp, canEnd] at hc ⊢

private theorem num_complete {b : Nat} {fs : List Frame} {r : Option Value} (n : Num) :
    ∃ w n' v, run ⟨b, fs, r, .number n⟩ w = some ⟨b, fs, r, .number n'⟩ ∧ n'.value? = some v := by
  cases hc : canEnd n.phase with
  | true => exact ⟨[], n, n.value, rfl, by simp [Num.value?, hc]⟩
  | false =>
    obtain ⟨n', hn', hc'⟩ := num_zero hc
    refine ⟨['0'], n', n'.value, ?_, by simp [Num.value?, hc']⟩
    rw [run_cons, step_number (n' := n') rfl hn', Option.bind_some]
    rfl

@[expose] def closer : Frame → Char
  | .array _ => ']'
  | .table _ _ _ => '}'

private theorem closer_number (f : Frame) : isNumberChar (closer f) = false := by
  cases f <;> rfl

private theorem run_close : ∀ (fs : List Frame) (f : Frame) (b : Nat) (r : Option Value),
    ∃ v, run ⟨b, f :: fs, r, .after⟩ ((f :: fs).map closer) = some ⟨b + fs.length + 1, [], some v, .after⟩
  | fs, f, b, r => by
    have g1 : gap ']' = false := gap_eq_false (by decide)
    have g2 : gap '}' = false := gap_eq_false (by decide)
    induction fs generalizing f b r with
    | nil =>
      cases f with
      | array items =>
        exact ⟨.array items.reverse.toArray, by simp [closer, run_cons, step, stepAfter, closeArray, deliver]⟩
      | table ms keys key =>
        exact ⟨.table (tableOfReversed ms), by
          simp [closer, run_cons, step, stepAfter, closeTable, deliver]⟩
    | cons f' fs ih =>
      have key : ∀ v : Value, ∃ f'', closer f'' = closer f' ∧
          deliver ⟨b + 1, f' :: fs, r, .after⟩ v = ⟨b + 1, f'' :: fs, r, .after⟩ := by
        intro v
        cases f' with
        | array items => exact ⟨.array (v :: items), rfl, rfl⟩
        | table ms keys k => exact ⟨.table ((k, v) :: ms) keys k, rfl, rfl⟩
      have hlen : b + (f' :: fs).length + 1 = b + 1 + fs.length + 1 := by simp; omega
      cases f with
      | array items =>
        obtain ⟨f'', hc, hd⟩ := key (.array items.reverse.toArray)
        obtain ⟨v, hv⟩ := ih f'' (b + 1) r
        refine ⟨v, ?_⟩
        rw [List.map_cons, run_cons, hlen]
        simp only [closer, step, stepAfter, g1, Bool.false_eq_true, ite_false, closeArray, List.reverse_toArray]
        simp only [Char.reduceEq, ite_false, ite_true]
        rw [hd, List.map_cons, ← hc, ← List.map_cons]
        exact hv
      | table ms keys k =>
        obtain ⟨f'', hc, hd⟩ := key (.table (tableOfReversed ms))
        obtain ⟨v, hv⟩ := ih f'' (b + 1) r
        refine ⟨v, ?_⟩
        rw [List.map_cons, run_cons, hlen]
        simp only [closer, step, stepAfter, g2, Bool.false_eq_true, ite_false, closeTable]
        simp only [Char.reduceEq, ite_false, ite_true]
        rw [hd, List.map_cons, ← hc, ← List.map_cons]
        exact hv

private theorem finish_of_after {st₁ st₂ : State} (h : flush st₁ = some st₂) (hm : st₂.mode = .after)
    (htop : st₂.frames = [] → st₂.result.isSome) : ∃ w v, (run st₁ w).bind finish = some v := by
  rcases st₂ with ⟨b, fs, r, m⟩
  simp only at hm
  subst hm
  cases fs with
  | nil =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (htop rfl)
    refine ⟨[], v, ?_⟩
    simp only at hv
    simp [finish, h, done, hv]
  | cons f fs =>
    obtain ⟨v, hv⟩ := run_close fs f b r
    refine ⟨(f :: fs).map closer, v, ?_⟩
    rw [List.map_cons, run_flush h (closer_number f), ← List.map_cons, hv]
    simp [finish, flush, done]

private theorem top_result (st : State) (v : Value) : (deliver st v).frames = [] → (deliver st v).result.isSome := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => intro; rfl
  | cons f fs => cases f <;> intro h <;> cases h

private theorem deliver_literal (b : Nat) (fs : List Frame) (r : Option Value) (w : Word)
    (k : Nat) (v : Value) : deliver ⟨b, fs, r, .literal w k⟩ v = deliver ⟨b, fs, r, .value⟩ v := by
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

private theorem run_literal_rest (b : Nat) (fs : List Frame) (r : Option Value) {w : Word} {k : Nat}
    (hk0 : 0 < k) (hk : k < w.chars.length) :
    run ⟨b, fs, r, .literal w k⟩ (w.chars.drop k) = some (deliver ⟨b, fs, r, .value⟩ w.value) := by
  match w, k, hk0, hk with
  | .null, 1, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value, deliver_literal]
  | .null, 2, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value, deliver_literal]
  | .null, 3, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value, deliver_literal]
  | .null, k + 4, _, hk =>
    simp only [Word.chars, List.length_cons, List.length_nil] at hk
    omega
  | .true, 1, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value, deliver_literal]
  | .true, 2, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value, deliver_literal]
  | .true, 3, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value, deliver_literal]
  | .true, k + 4, _, hk =>
    simp only [Word.chars, List.length_cons, List.length_nil] at hk
    omega
  | .false, 1, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value, deliver_literal]
  | .false, 2, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value, deliver_literal]
  | .false, 3, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value, deliver_literal]
  | .false, 4, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value, deliver_literal]
  | .false, k + 5, _, hk =>
    simp only [Word.chars, List.length_cons, List.length_nil] at hk
    omega

private theorem finish_via {st st₁ : State} {w : List Char} (hr : run st w = some st₁)
    (hf : ∃ w' v, (run st₁ w').bind finish = some v) : ∃ w v, (run st w).bind finish = some v := by
  obtain ⟨w', v, hw⟩ := hf
  exact ⟨w ++ w', v, by rw [run_append, hr]; simpa using hw⟩

private theorem finish_deliver (st : State) (v : Value) : ∃ w u, (run (deliver st v) w).bind finish = some u :=
  finish_of_after (flush_after (mode_deliver _ _)) (mode_deliver _ _) (top_result _ _)

private theorem finish_colon (b : Nat) (fs : List Frame) (r : Option Value) :
    ∃ w v, (run ⟨b, fs, r, .colon⟩ w).bind finish = some v := by
  have hr : run ⟨b, fs, r, .colon⟩ [':'] = some ⟨b, fs, r, .value⟩ := by simp [run_cons, step, stepColon]
  exact finish_via hr (finish_via (run_word _ rfl .null) (finish_deliver _ _))

private theorem complete_inv {cs : List Char} {st : State} (h : Inv cs st) : ∃ w v,
    (run st w).bind finish = some v := by
  rcases st with ⟨b, fs, r, m⟩
  cases m with
  | value => exact finish_via (run_word _ rfl .null) (finish_deliver _ _)
  | after =>
    cases fs with
    | nil =>
      obtain ⟨a, vt, v, w, -, hr, -⟩ := h
      exact finish_of_after (flush_after rfl) rfl (fun _ => by simp only at hr; simp [hr])
    | cons f fs => exact finish_of_after (flush_after rfl) rfl (fun h => by cases h)
  | colon => exact finish_colon b fs r
  | key =>
    match fs, h with
    | .table ms keys pk :: fs', ⟨_, _, _, _, _, hk, _⟩ =>
      have hr : run ⟨b, .table ms keys pk :: fs', r, .key⟩ ['"'] =
          some ⟨b, .table ms keys pk :: fs', r, .string true "" .none⟩ := by
        simp [run_cons, step, stepKey]
      obtain ⟨w, keys', s, hw⟩ := key_complete (b := b) (r := r) strPre_start hk
      exact finish_via hr (finish_via hw (finish_colon b _ r))
  | literal w k =>
    obtain ⟨_, _, hk0, hk, _⟩ := h
    exact finish_via (run_literal_rest b fs r hk0 hk) (finish_deliver _ _)
  | number n =>
    obtain ⟨w, n', v, hw, hv⟩ := num_complete (b := b) (fs := fs) (r := r) n
    have hf : flush ⟨b, fs, r, .number n'⟩ = some (deliver ⟨b, fs, r, .number n'⟩ v) := by
      simp [flush, hv]
    exact finish_via hw (finish_of_after hf (mode_deliver _ _) (top_result _ _))
  | string key held e =>
    cases key with
    | false =>
      obtain ⟨pre, tok, -, -, hp⟩ := h
      obtain ⟨w, held', hw⟩ := str_complete (b := b) (fs := fs) (r := r) hp
      have h2 : run ⟨b, fs, r, .string false held' .none⟩ ['"'] =
          some (deliver ⟨b, fs, r, .string false held' .none⟩ (.string held')) := by
        simp [run_cons, step, stepString, closeString]
      exact finish_via hw (finish_via h2 (finish_deliver _ _))
    | true =>
      match fs, h with
      | .table ms keys pk :: fs', ⟨_, _, tok, _, _, _, hk, _, hp⟩ =>
        obtain ⟨w, keys', s, hw⟩ := key_complete (b := b) (r := r) hp hk
        exact finish_via hw (finish_colon b _ r)

theorem alive_run (d : Nat) (cs : List Char) :
    (run (start d) cs).isSome ↔ ∃ rest v, Strict (cs ++ rest) v ∧ v.depth ≤ d := by
  constructor
  · intro h
    cases hr : run (start d) cs with
    | none => simp [hr] at h
    | some st =>
      have hinv : Inv cs st := by simpa using run_inv (inv_start d) hr
      obtain ⟨w, v, hw⟩ := complete_inv hinv
      refine ⟨w, v, (finish_run d (cs ++ w) v).mp ?_⟩
      rw [run_append, hr]
      simpa using hw
  · rintro ⟨rest, v, ht, hd⟩
    have := text_run ht hd
    rw [run_append] at this
    cases hr : run (start d) cs with
    | none => simp [hr] at this
    | some st => rfl

theorem ne_wide {c d : Char} (hc : 0x80 ≤ c.toNat) (hd : d.toNat < 0x80) : c ≠ d := by
  rintro rfl
  omega

private theorem isDigit_wide {c : Char} (hc : 0x80 ≤ c.toNat) : c.isDigit = false := by
  cases h : c.isDigit with
  | false => rfl
  | true =>
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    have : c.toNat ≤ 57 := h.2
    omega

theorem hexValue_wide {c : Char} (hc : 0x80 ≤ c.toNat) : hexValue? c = none := by
  unfold hexValue?
  have h1 : ¬(c ≤ '9') := fun h => by
    have : c.toNat ≤ 57 := h
    omega
  have h2 : ¬(c ≤ 'f') := fun h => by
    have : c.toNat ≤ 102 := h
    omega
  have h3 : ¬(c ≤ 'F') := fun h => by
    have : c.toNat ≤ 70 := h
    omega
  simp [h1, h2, h3]

theorem unescape_wide {c : Char} (hc : 0x80 ≤ c.toNat) : unescape? c = none := by
  cases h : unescape? c with
  | none => rfl
  | some d =>
    unfold unescape? at h
    split at h <;> first | (cases h; simp at hc) | cases h

private theorem word_narrow {w : Word} {k : Nat} {r : Char} (h : w.chars[k]? = some r) : r.toNat < 0x80 := by
  have hm := List.mem_of_getElem? h
  cases w <;> simp [Word.chars] at hm <;> rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem gap_wide {c : Char} (hc : 0x80 ≤ c.toNat) : gap c = false := by
  cases h : gap c with
  | false => rfl
  | true => rcases gap_ws.mp h with rfl | rfl | rfl | rfl <;> simp at hc

private theorem number_wide {c : Char} (hc : 0x80 ≤ c.toNat) : isNumberChar c = false := by
  simp [isNumberChar, isDigit_wide hc, ne_wide hc (d := '.') (by decide), ne_wide hc (d := 'e') (by decide),
    ne_wide hc (d := 'E') (by decide), ne_wide hc (d := '+') (by decide), ne_wide hc (d := '-') (by decide)]

private theorem stepAfter_wide (st : State) {c : Char} (hc : 0x80 ≤ c.toNat) : stepAfter st c = none := by
  have h1 := ne_wide (d := ',') hc (by decide)
  have h2 := ne_wide (d := ']') hc (by decide)
  have h3 := ne_wide (d := '}') hc (by decide)
  simp only [stepAfter, gap_wide hc, Bool.false_eq_true, ite_false]
  split <;> simp [h1, h2, h3]

private theorem numStart_wide {c : Char} (hc : 0x80 ≤ c.toNat) : numStart c = none := by
  simp [numStart, ne_wide hc (d := '-') (by decide), ne_wide hc (d := '0') (by decide), isDigit_wide hc]

private theorem step_wide_iff (st : State) {c : Char} (hc : 0x80 ≤ c.toNat) :
    (step st c).isSome = true ↔
      ∃ key held, st.mode = .string key held .none ∧ (strChar held .none c).isSome = true := by
  have ne : ∀ d : Char, d.toNat < 0x80 → c ≠ d := fun d hd => ne_wide hc hd
  rcases st with ⟨b, fs, r, m⟩
  cases m with
  | value =>
    have : stepValue ⟨b, fs, r, .value⟩ c = none := by
      simp [stepValue, startValue, gap_wide hc, ne ']' (by decide), ne 'n' (by decide), ne 't' (by decide),
        ne 'f' (by decide), ne '"' (by decide), ne '[' (by decide), ne '{' (by decide), numStart_wide hc]
    simp [step, this]
  | key =>
    have : stepKey ⟨b, fs, r, .key⟩ c = none := by
      simp [stepKey, gap_wide hc, ne '"' (by decide), ne '}' (by decide)]
    simp [step, this]
  | colon =>
    have : stepColon ⟨b, fs, r, .colon⟩ c = none := by
      simp [stepColon, gap_wide hc, ne ':' (by decide)]
    simp [step, this]
  | after => simp [step, stepAfter_wide _ hc]
  | literal w k =>
    have : stepLiteral ⟨b, fs, r, .literal w k⟩ w k c = none := by
      unfold stepLiteral
      split
      · rename_i x hx
        rw [ite_eq_right (ne x (word_narrow hx))]
      · rfl
    simp [step, this]
  | number n =>
    have : stepNumber ⟨b, fs, r, .number n⟩ n c = none := by
      simp only [stepNumber, number_wide hc, Bool.false_eq_true, ite_false]
      cases n.value? with
      | none => rfl
      | some v => simp [stepAfter_wide _ hc]
    simp [step, this]
  | string key held e =>
    cases e with
    | none =>
      simp only [step, stepString, strStep, ne '"' (by decide), ite_false, Option.isSome_map]
      constructor
      · intro h
        exact ⟨key, held, rfl, h⟩
      · rintro ⟨_, _, hm, h⟩
        cases hm
        exact h
    | _ =>
      have hs : ∀ e', e' ≠ Escape.none → strChar held e' c = none →
          step ⟨b, fs, r, .string key held e'⟩ c = none := by
        intro e' he' h
        cases e' <;> simp_all [step, stepString, strStep]
      rw [hs _ (by simp) (by
        simp [strChar, ne 'u' (by decide), ne '\\' (by decide), hexValue_wide hc, unescape_wide hc])]
      simp

private def Allowed (x : Nat) : Prop := (0x80 ≤ x ∧ x ≤ 0xD7FF) ∨ (0xE000 ≤ x ∧ x ≤ 0x10FFFF)

private theorem allowed_valid {x : Nat} (h : Allowed x) : x.isValidChar ∧ 0x80 ≤ x := by
  rcases h with h | h
  · exact ⟨Or.inl (by omega), h.1⟩
  · exact ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩

private theorem wide_spec {a hi : Nat} (ha : 0x80 ≤ a) (h : wide a hi = true) : ∃ x, a ≤ x ∧ x ≤ hi ∧ Allowed x := by
  simp only [wide, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact ⟨a, Nat.le_refl _, h.1, .inl ⟨ha, h.2⟩⟩
  · by_cases ha' : a ≤ 0xE000
    · exact ⟨0xE000, ha', h.1.2, .inr ⟨by decide, by decide⟩⟩
    · exact ⟨a, Nat.le_refl _, h.1.1, .inr ⟨by omega, h.2⟩⟩

private theorem wide_of {a hi x : Nat} (h1 : a ≤ x) (h2 : x ≤ hi) (h : Allowed x) : wide a hi = true := by
  simp only [Allowed] at h
  simp only [wide, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem accept_wide {held : String} {c : Char} (hc : 0x80 ≤ c.toNat) :
    (strChar held .none c).isSome = true ↔ Allowed c.toNat := by
  have hv : c.toNat.isValidChar := c.valid
  have h2 := ne_wide (d := '\\') hc (by decide)
  have : ¬c.toNat < 0x20 := by omega
  simp only [strChar, h2, this, ite_false, Option.isSome_some, true_iff]
  simp only [Allowed]
  rcases hv with hv | hv <;> omega

theorem stepRange_iff (st : State) {lo hi : Nat} (hlo : 0x80 ≤ lo) :
    stepRange st lo hi = true ↔ ∃ c : Char, lo ≤ c.toNat ∧ c.toNat ≤ hi ∧ (step st c).isSome = true := by
  constructor
  · intro h
    unfold stepRange at h
    split at h
    · rename_i k held hm
      obtain ⟨x, h1, h2, h3⟩ := wide_spec hlo h
      obtain ⟨hx, hx8⟩ := allowed_valid h3
      have hv := toNat_ofNat_valid hx
      refine ⟨Char.ofNat x, by rw [hv]; exact h1, by rw [hv]; exact h2, ?_⟩
      rw [step_wide_iff _ (by rw [hv]; exact hx8)]
      exact ⟨k, held, hm, (accept_wide (by rw [hv]; exact hx8)).mpr (by rw [hv]; exact h3)⟩
    · cases h
  · rintro ⟨c, h1, h2, h3⟩
    obtain ⟨k, held, hm, ha⟩ := (step_wide_iff st (by omega)).mp h3
    simp only [stepRange, hm]
    exact wide_of h1 h2 ((accept_wide (by omega)).mp ha)

end Scan

end ExactJSON
