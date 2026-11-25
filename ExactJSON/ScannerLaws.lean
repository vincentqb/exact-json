module

public import ExactJSON.Scanner

public section

namespace ExactJSON

namespace Scan

open Rfc8259

@[simp] theorem run_nil (st : State) : run st [] = some st := rfl

theorem run_cons (st : State) (c : Char) (cs : List Char) : run st (c :: cs) = (step st c).bind (run · cs) := by
  simp [run, List.foldlM_cons]

theorem run_append (st : State) (xs ys : List Char) : run st (xs ++ ys) = (run st xs).bind (run · ys) := by
  simp [run, List.foldlM_append]

@[simp] private theorem deliver_mode (st : State) (m : Mode) (v : Value) : deliver
    { st with mode := m } v = deliver st v := by
  rcases st with ⟨b, fs, r, m'⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

@[simp] private theorem budget_deliver (st : State) (v : Value) : (deliver st v).budget = st.budget := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

@[simp] private theorem mode_deliver (st : State) (v : Value) : (deliver st v).mode = .after := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

private theorem isWs_iff {c : Char} : isWs c = true ↔ c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r' := by
  simp [isWs, or_assoc]

private theorem ws_iff {w : List Char} : Ws w ↔ ∀ c ∈ w, isWs c = true := by
  simp only [Ws, isWs_iff]

private theorem number_of_ws {c : Char} (h : isWs c = true) : isNumberChar c = false := by
  rcases isWs_iff.mp h with rfl | rfl | rfl | rfl <;> rfl

private theorem step_ws {st : State} {c : Char} (hc : isWs c = true)
    (hm : st.mode = .value ∨ st.mode = .key ∨ st.mode = .colon ∨ st.mode = .after) : step st c = some st := by
  rcases hm with hm | hm | hm | hm <;> simp [step, hm, stepValue, stepKey, stepColon, stepAfter, hc]

private theorem run_ws {st : State} (hm : st.mode = .value ∨ st.mode = .key ∨ st.mode = .colon ∨ st.mode = .after) :
    ∀ {w : List Char}, Ws w → run st w = some st
  | [], _ => rfl
  | c :: w, h => by
    rw [run_cons, step_ws ((ws_iff.mp h) c List.mem_cons_self) hm]
    exact run_ws hm (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem not_number {c : Char} (h : isNumberChar c = false) :
    c.isDigit = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E' ∧ c ≠ '+' ∧ c ≠ '-' := by
  simp only [isNumberChar, isExp, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2.1, h.1.1.2.2, h.1.2, h.2⟩

private theorem step_flush {st : State} {c : Char} (hc : isNumberChar c = false) :
    step st c = (flush st).bind (step · c) := by
  obtain ⟨hd, hp, he, hE, hplus, hminus⟩ := not_number hc
  have h0 : c ≠ '0' := fun h => by subst h; exact absurd hd (by decide)
  have hx : isExp c = false := by simp [isExp, he, hE]
  cases hm : st.mode with
  | number n =>
    simp only [step, hm, flush]
    cases hph : n.phase <;> simp [stepNumber, numStep, hph, canEnd, stopNumber, hd, hp, hx, hplus, hminus, h0]
  | _ => simp [step, hm, flush]

private theorem run_flush {st st' : State} (h : flush st = some st') {c : Char} {cs : List Char}
    (hc : isNumberChar c = false) : run st (c :: cs) = run st' (c :: cs) := by
  rw [run_cons, run_cons, step_flush hc, h]
  rfl

private theorem flush_after {st : State} (h : st.mode = .after) : flush st = some st := by
  simp [flush, h]

private theorem hexValue_lt {c : Char} {h : Nat} (hh : hexValue? c = some h) : h < 16 := by
  unfold hexValue? at hh
  have hc := c.toNat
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

private theorem hex4_some {a b c d : Char} {u : Nat} (h : hex4? a b c d = some u) :
    ∃ ha hb hc hd, hexValue? a = some ha ∧ hexValue? b = some hb ∧ hexValue? c = some hc ∧ hexValue? d = some hd ∧
      u = ha * 4096 + hb * 256 + hc * 16 + hd := by
  unfold hex4? at h
  cases ha : hexValue? a <;> cases hb : hexValue? b <;> cases hc : hexValue? c <;> cases hd : hexValue? d <;>
    simp_all [bind, Option.bind, pure]

private theorem step_plain (st : State) (key : Bool) (acc : List Char) {c : Char}
    (h1 : 0x20 ≤ c.toNat) (h2 : c ≠ '"') (h3 : c ≠ '\\') :
    step { st with mode := .string key acc .none } c = some { st with mode := .string key (c :: acc) .none } := by
  simp [step, stepString, strStep, h2, h3, Nat.not_lt.mpr h1]

private theorem run_escape (st : State) (key : Bool) (acc : List Char) {e c : Char} (he : unescape? e = some c)
    (t : List Char) :
    run { st with mode := .string key acc .none } ('\\' :: e :: t) = run
      { st with mode := .string key (c :: acc) .none } t := by
  have hu : e ≠ 'u' := by
    rintro rfl
    simp [unescape?] at he
  simp [run_cons, step, stepString, strStep, hu, he]

private theorem run_unicode (st : State) (key : Bool) (acc : List Char) {a b c d : Char} {u : Nat}
    (hu : hex4? a b c d = some u) (hr : u < 0xD800 ∨ 0xE000 ≤ u) (t : List Char) :
    run { st with mode := .string key acc .none } ('\\' :: 'u' :: a :: b :: c :: d :: t) =
      run { st with mode := .string key (Char.ofNat u :: acc) .none } t := by
  obtain ⟨ha, hb, hc, hd, hha, hhb, hhc, hhd, rfl⟩ := hex4_some hu
  have la := hexValue_lt hha
  have lb := hexValue_lt hhb
  have lc := hexValue_lt hhc
  have ld := hexValue_lt hhd
  have h1 : ¬(0xDC ≤ ha * 16 + hb ∧ ha * 16 + hb ≤ 0xDF) := by omega
  have h3 : ((ha * 16 + hb) * 16 + hc) * 16 + hd = ha * 4096 + hb * 256 + hc * 16 + hd := by omega
  have h4 : ¬(0xD800 ≤ ha * 4096 + hb * 256 + hc * 16 + hd ∧ ha * 4096 + hb * 256 + hc * 16 + hd < 0xDC00) := by omega
  simp [run_cons, step, stepString, strStep, hha, hhb, hhc, hhd, h1, h3, h4]

private theorem run_surrogates (st : State) (key : Bool) (acc : List Char) {a b c d e f g h : Char} {high low : Nat}
    (hh : hex4? a b c d = some high) (h1 : 0xD800 ≤ high) (h2 : high < 0xDC00) (hl : hex4? e f g h = some low)
    (h3 : 0xDC00 ≤ low) (h4 : low < 0xE000) (t : List Char) :
    run { st with mode := .string key acc .none }
      ('\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: t) =
      run { st with mode := .string key (pairChar high low :: acc) .none } t := by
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
  have k2 : 0xD800 ≤ ((x1 * 16 + x2) * 16 + x3) * 16 + x4 ∧ ((x1 * 16 + x2) * 16 + x3) * 16 + x4 < 0xDC00 := by omega
  have k3 : y1 = 0xD := by omega
  subst k3
  have k4 : 0xDC ≤ 0xD * 16 + y2 ∧ 0xD * 16 + y2 ≤ 0xDF := by omega
  have k5 : ((0xD * 16 + y2) * 16 + y3) * 16 + y4 = 0xD * 4096 + y2 * 256 + y3 * 16 + y4 := by omega
  have k6 : ((x1 * 16 + x2) * 16 + x3) * 16 + x4 = x1 * 4096 + x2 * 256 + x3 * 16 + x4 := by omega
  have k7 : 0xD800 ≤ x1 * 4096 + x2 * 256 + x3 * 16 + x4 ∧ x1 * 4096 + x2 * 256 + x3 * 16 + x4 < 0xDC00 := by omega
  simp [run_cons, step, stepString, strStep, e1, e2, e3, e4, f1, f2, f3, f4, k1, k4, pairChar, k5, k6, k7]

private theorem chars_run : ∀ {t held : List Char}, Chars t held → ∀ (st : State) (key : Bool) (acc : List Char),
    run { st with mode := .string key acc .none } t = some { st with mode := .string key (held.reverse ++ acc) .none }
  | _, _, .nil, st, key, acc => by simp
  | _, _, .plain h1 h2 h3 ht, st, key, acc => by
    rw [run_cons, step_plain st key acc h1 h2 h3]
    simp only [Option.bind_some]
    rw [chars_run ht st key]
    simp
  | _, _, .escape he ht, st, key, acc => by
    rw [run_escape st key acc he, chars_run ht st key]
    simp
  | _, _, .unicode hu hr ht, st, key, acc => by
    rw [run_unicode st key acc hu hr, chars_run ht st key]
    simp
  | _, _, .surrogates hh h1 h2 hl h3 h4 ht, st, key, acc => by
    rw [run_surrogates st key acc hh h1 h2 hl h3 h4, chars_run ht st key]
    simp [pairChar]

private theorem str_run {cs : List Char} {s : String} (h : Str cs s) (st : State) (hm : st.mode = .value) :
    run st cs = some (deliver st (.string s)) := by
  obtain ⟨t, held, rfl, ht, rfl⟩ := h
  rw [List.cons_append, run_cons]
  have h1 : step st '"' = some { st with mode := .string false [] .none } := by
    simp [step, hm, stepValue, startValue, isWs]
  rw [h1]
  simp only [Option.bind_some]
  rw [run_append, chars_run ht st false []]
  simp [run_cons, step, stepString, strStep, closeString]

private theorem key_run {k : List Char} {key : String} (h : Str k key) (st : State) {ms : List (String × Value)}
    {keys : Std.TreeSet String compare} {pending : String} {fs : List Frame} (hm : st.mode = .key)
    (hf : st.frames = .table ms keys pending :: fs) (hk : keys.contains key = false) :
    run st k = some ⟨st.budget, .table ms (keys.insert key) key :: fs, st.result, .colon⟩ := by
  obtain ⟨t, held, rfl, ht, rfl⟩ := h
  rw [List.cons_append, run_cons]
  have h1 : step st '"' = some { st with mode := .string true [] .none } := by
    simp [step, hm, stepKey, isWs]
  rw [h1]
  simp only [Option.bind_some]
  rw [run_append, chars_run ht st true []]
  have hk' : String.ofList held ∉ keys := by
    rw [Std.TreeSet.mem_iff_contains, hk]
    simp
  simp [run_cons, step, stepString, strStep, closeString, closeKey, hf, hk']

private theorem run_word (st : State) (hm : st.mode = .value) (w : Word) :
    run st w.chars = some (deliver st w.value) := by
  cases w <;> simp [Word.chars, run_cons, step, hm, stepValue, startValue, stepLiteral, isWs, Word.value]

private theorem ne_of_lt_wide {c d : Char} (hc : 0x80 ≤ c.toNat) (hd : d.toNat < 0x80) : c ≠ d := by
  rintro rfl
  omega

private theorem hexValue_wide {c : Char} (hc : 0x80 ≤ c.toNat) : hexValue? c = none := by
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

private theorem unescape_narrow {c d : Char} (h : unescape? c = some d) : c.toNat < 0x80 := by
  unfold unescape? at h
  split at h <;> first | decide | cases h

private theorem unescape_wide {c : Char} (hc : 0x80 ≤ c.toNat) : unescape? c = none := by
  cases h : unescape? c with
  | none => rfl
  | some d => exact absurd (unescape_narrow h) (by omega)

private theorem word_narrow {w : Word} {k : Nat} {r : Char} (h : w.chars[k]? = some r) : r.toNat < 0x80 := by
  have hm := List.mem_of_getElem? h
  cases w <;> simp [Word.chars] at hm <;> rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem isWs_wide {c : Char} (hc : 0x80 ≤ c.toNat) : isWs c = false := by
  cases h : isWs c with
  | false => rfl
  | true => rcases isWs_iff.mp h with rfl | rfl | rfl | rfl <;> simp at hc

private theorem isDigit_wide {c : Char} (hc : 0x80 ≤ c.toNat) : c.isDigit = false := by
  cases h : c.isDigit with
  | false => rfl
  | true =>
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    have : c.toNat ≤ 57 := h.2
    omega

private theorem stepAfter_wide (st : State) {c : Char} (hc : 0x80 ≤ c.toNat) : stepAfter st c = none := by
  have h1 := ne_of_lt_wide (d := ',') hc (by decide)
  have h2 := ne_of_lt_wide (d := ']') hc (by decide)
  have h3 := ne_of_lt_wide (d := '}') hc (by decide)
  unfold stepAfter
  simp only [isWs_wide hc, Bool.false_eq_true, ite_false]
  split <;> first | rfl | simp [h1, h2, h3]

private theorem step_wide_isSome (st : State) {c : Char} (hc : 0x80 ≤ c.toNat) :
    (step st c).isSome = match st.mode with
      | .string _ _ .none => true
      | _ => false := by
  have ne : ∀ d : Char, d.toNat < 0x80 → c ≠ d := fun d hd => ne_of_lt_wide hc hd
  have hd := isDigit_wide hc
  have hw := isWs_wide hc
  have hx : isExp c = false := by simp [isExp, ne 'e' (by decide), ne 'E' (by decide)]
  have hlow : ¬c.toNat < 0x20 := by omega
  rcases st with ⟨b, fs, r, m⟩
  cases m with
  | value =>
    simp [step, stepValue, startValue, hw, hd, ne ']' (by decide), ne 'n' (by decide), ne 't' (by decide),
      ne 'f' (by decide), ne '"' (by decide), ne '[' (by decide), ne '{' (by decide), ne '-' (by decide),
      ne '0' (by decide)]
  | key =>
    simp [step, stepKey, hw, ne '"' (by decide), ne '}' (by decide)]
  | colon => simp [step, stepColon, hw, ne ':' (by decide)]
  | after => simp [step, stepAfter_wide _ hc]
  | literal w k =>
    simp only [step, stepLiteral]
    split
    · rename_i r hr
      simp [ne r (word_narrow hr)]
    · rfl
  | number n =>
    simp only [step, stepNumber, numStep]
    cases n.phase <;> simp [hd, hx, ne '0' (by decide), ne '.' (by decide), ne '+' (by decide), ne '-' (by decide),
      stopNumber, stepAfter_wide _ hc]
  | string key held e =>
    cases e with
    | none => simp [step, stepString, strStep, ne '"' (by decide), ne '\\' (by decide), hlow]
    | backslash => simp [step, stepString, strStep, ne 'u' (by decide), unescape_wide hc]
    | unicode n code => simp [step, stepString, strStep, hexValue_wide hc]
    | high h => simp [step, stepString, strStep, ne '\\' (by decide)]
    | highBackslash h => simp [step, stepString, strStep, ne 'u' (by decide)]
    | low h n code => simp [step, stepString, strStep, hexValue_wide hc]

theorem step_wide (st : State) {c c' : Char} (hc : 0x80 ≤ c.toNat) (hc' : 0x80 ≤ c'.toNat) :
    (step st c).isSome = (step st c').isSome := by
  rw [step_wide_isSome st hc, step_wide_isSome st hc']

private theorem digit_ne {c d : Char} (hc : c.isDigit = true) (hd : d.isDigit = false) : c ≠ d := by
  rintro rfl
  rw [hc] at hd
  cases hd

private theorem run_whole_digits (st : State) (n : Num) (hn : n.phase = .whole) :
    ∀ {ds : List Char}, (∀ c ∈ ds, c.isDigit = true) →
      run { st with mode := .number n } ds = some { st with mode := .number { n with whole := ds.reverse ++ n.whole } }
  | [], _ => by simp
  | c :: ds, h => by
    have hc := h c List.mem_cons_self
    rw [run_cons]
    have e : step { st with mode := .number n } c = some
      { st with mode := .number { n with whole := c :: n.whole } } := by
      simp [step, stepNumber, numStep, hn, hc]
    rw [e]
    simp only [Option.bind_some]
    rw [run_whole_digits st { n with whole := c :: n.whole } hn (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

private theorem run_fraction_digits (st : State) (n : Num) (hn : n.phase = .fraction) :
    ∀ {ds : List Char}, (∀ c ∈ ds, c.isDigit = true) →
      run { st with mode := .number n } ds =
        some { st with mode := .number { n with fraction := n.fraction.map (ds.reverse ++ ·) } }
  | [], _ => by simp
  | c :: ds, h => by
    have hc := h c List.mem_cons_self
    rw [run_cons]
    have e : step { st with mode := .number n } c =
        some { st with mode := .number { n with fraction := n.fraction.map (c :: ·) } } := by
      simp [step, stepNumber, numStep, hn, hc]
    rw [e]
    simp only [Option.bind_some]
    rw [run_fraction_digits st { n with fraction := n.fraction.map (c :: ·) } hn
      (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [Option.map_map, Function.comp_def]

private theorem run_power_digits (st : State) (n : Num) (hn : n.phase = .power) :
    ∀ {ds : List Char}, (∀ c ∈ ds, c.isDigit = true) →
      run { st with mode := .number n } ds =
        some { st with mode := .number { n with power := n.power.map (ds.reverse ++ ·) } }
  | [], _ => by simp
  | c :: ds, h => by
    have hc := h c List.mem_cons_self
    rw [run_cons]
    have e : step { st with mode := .number n } c =
        some { st with mode := .number { n with power := n.power.map (c :: ·) } } := by
      simp [step, stepNumber, numStep, hn, hc]
    rw [e]
    simp only [Option.bind_some]
    rw [run_power_digits st { n with power := n.power.map (c :: ·) } hn (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [Option.map_map, Function.comp_def]

private theorem run_whole (st : State) (hm : st.mode = .value) (negative : Bool) {w : List Char} (hw : Whole w) :
    ∃ p, (p = .zero ∨ p = .whole) ∧ run st ((if negative then ['-'] else []) ++ w) =
      some { st with mode := .number ⟨negative, w.reverse, none, false, none, p⟩ } := by
  obtain ⟨⟨hne, hdig⟩, hz⟩ := hw
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd := hdig d List.mem_cons_self
  have hds : ∀ c ∈ ds, c.isDigit = true := fun c hc => hdig c (List.mem_cons_of_mem _ hc)
  by_cases h0 : d = '0'
  · subst h0
    have : ds = [] := by simpa using hz rfl
    subst this
    refine ⟨.zero, Or.inl rfl, ?_⟩
    cases negative <;> simp [run_cons, step, hm, stepValue, startValue, stepNumber, numStep, isWs, startNumber]
  · refine ⟨.whole, Or.inr rfl, ?_⟩
    have hn : ∀ x : Char, x.isDigit = false → d ≠ x := fun x hx => digit_ne hd hx
    have s1 : ∀ st' : State, st'.mode = .value →
        step st' d = some { st' with mode := startNumber false [d] .whole } := by
      intro st' hm'
      simp [step, hm', stepValue, startValue, hn ' ' (by decide), hn ']' (by decide), hn 'n' (by decide),
        hn 't' (by decide), hn 'f' (by decide), hn '"' (by decide), hn '[' (by decide), hn '{' (by decide),
        hn '-' (by decide), h0, hd, isWs, hn '\t' (by decide), hn '\n' (by decide), hn '\r' (by decide)]
    cases negative
    · simp only [Bool.false_eq_true, ite_false, List.nil_append]
      rw [run_cons, s1 st hm]
      simp only [Option.bind_some]
      rw [show ({ st with mode := startNumber false [d] Phase.whole } : State) =
        { st with mode := .number ⟨false, [d], none, false, none, .whole⟩ } from rfl,
        run_whole_digits st _ rfl hds]
      simp
    · simp only [ite_true, List.cons_append, List.nil_append]
      rw [run_cons]
      have s0 : step st '-' = some { st with mode := startNumber true [] .minus } := by
        simp [step, hm, stepValue, startValue, isWs]
      rw [s0]
      simp only [Option.bind_some]
      rw [run_cons]
      have s2 : step { st with mode := startNumber true [] .minus } d =
          some { st with mode := .number ⟨true, [d], none, false, none, .whole⟩ } := by
        simp [step, startNumber, stepNumber, numStep, h0, hd]
      rw [s2]
      simp only [Option.bind_some]
      rw [run_whole_digits st _ rfl hds]
      simp

private theorem run_fraction (st : State) {negative : Bool} {wr : List Char} {p : Phase} (hp : p = .zero ∨ p = .whole)
    {f : List Char} {fr : Option (List Char)} (hf : Fraction f fr) :
    run { st with mode := .number ⟨negative, wr, none, false, none, p⟩ } f =
      some { st with mode := .number ⟨negative, wr, fr.map List.reverse, false, none,
        if fr.isSome then .fraction else p⟩ } := by
  cases hf with
  | none => simp
  | some hds =>
    rename_i ds
    obtain ⟨hne, hdig⟩ := hds
    obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hd := hdig d List.mem_cons_self
    have hds' : ∀ c ∈ ds', c.isDigit = true := fun c hc => hdig c (List.mem_cons_of_mem _ hc)
    have s1 : step { st with mode := .number ⟨negative, wr, none, false, none, p⟩ } '.' =
        some { st with mode := .number ⟨negative, wr, some [], false, none, .point⟩ } := by
      rcases hp with rfl | rfl <;> simp [step, stepNumber, numStep]
    rw [run_cons, s1]
    simp only [Option.bind_some]
    rw [run_cons]
    have s2 : step { st with mode := .number ⟨negative, wr, some [], false, none, .point⟩ } d =
        some { st with mode := .number ⟨negative, wr, some [d], false, none, .fraction⟩ } := by
      simp [step, stepNumber, numStep, hd]
    rw [s2]
    simp only [Option.bind_some]
    rw [run_fraction_digits st _ rfl hds']
    simp

private theorem exp_step (st : State) {negative : Bool} {wr : List Char} {fro : Option (List Char)} {p : Phase}
    (hp : p = .zero ∨ p = .whole ∨ p = .fraction) {e : Char} (he : e = 'e' ∨ e = 'E') :
    step { st with mode := .number ⟨negative, wr, fro, false, none, p⟩ } e =
      some { st with mode := .number ⟨negative, wr, fro, false, some [], .exponent⟩ } := by
  rcases he with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> simp [step, stepNumber, numStep, isExp]

private theorem run_power (st : State) {negative : Bool} {wr : List Char} {fro : Option (List Char)} (minus : Bool)
    {ds : List Char} (hds : Digits ds) :
    run { st with mode := .number ⟨negative, wr, fro, minus, some [], .sign⟩ } ds =
      some { st with mode := .number ⟨negative, wr, fro, minus, some ds.reverse, .power⟩ } := by
  obtain ⟨hne, hdig⟩ := hds
  obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd := hdig d List.mem_cons_self
  have hds' : ∀ c ∈ ds', c.isDigit = true := fun c hc => hdig c (List.mem_cons_of_mem _ hc)
  rw [run_cons]
  have s : step { st with mode := .number ⟨negative, wr, fro, minus, some [], .sign⟩ } d =
      some { st with mode := .number ⟨negative, wr, fro, minus, some [d], .power⟩ } := by
    simp [step, stepNumber, numStep, hd]
  rw [s]
  simp only [Option.bind_some]
  rw [run_power_digits st _ rfl hds']
  simp

private theorem run_exponent (st : State) {negative : Bool} {wr : List Char} {fro : Option (List Char)} {p : Phase}
    (hp : p = .zero ∨ p = .whole ∨ p = .fraction) {e : List Char} {ex : Option Int} (he : Exponent e ex) :
    ∃ minus pw p', canEnd p' = true ∧
      pw.map (fun ds => if minus then -(digitsValue ds.reverse : Int) else (digitsValue ds.reverse : Int)) = ex ∧
      run { st with mode := .number ⟨negative, wr, fro, false, none, p⟩ } e =
        some { st with mode := .number ⟨negative, wr, fro, minus, pw, p'⟩ } := by
  cases he with
  | none => exact ⟨false, none, p, by rcases hp with rfl | rfl | rfl <;> rfl, rfl, by simp⟩
  | plain hE hds =>
    rename_i e ds
    obtain ⟨hne, hdig⟩ := hds
    obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hd := hdig d List.mem_cons_self
    have hds' : ∀ c ∈ ds', c.isDigit = true := fun c hc => hdig c (List.mem_cons_of_mem _ hc)
    refine ⟨false, some (d :: ds').reverse, .power, rfl, by simp, ?_⟩
    rw [run_cons, exp_step st hp hE]
    simp only [Option.bind_some]
    rw [run_cons]
    have s : step { st with mode := .number ⟨negative, wr, fro, false, some [], .exponent⟩ } d =
        some { st with mode := .number ⟨negative, wr, fro, false, some [d], .power⟩ } := by
      simp [step, stepNumber, numStep, hd, digit_ne hd (d := '+') (by decide), digit_ne hd (d := '-') (by decide)]
    rw [s]
    simp only [Option.bind_some]
    rw [run_power_digits st _ rfl hds']
    simp
  | plus hE hds =>
    rename_i e ds
    refine ⟨false, some ds.reverse, .power, rfl, by simp, ?_⟩
    rw [run_cons, exp_step st hp hE]
    simp only [Option.bind_some]
    rw [run_cons]
    have s : step { st with mode := .number ⟨negative, wr, fro, false, some [], .exponent⟩ } '+' =
        some { st with mode := .number ⟨negative, wr, fro, false, some [], .sign⟩ } := by
      simp [step, stepNumber, numStep]
    rw [s]
    simp only [Option.bind_some]
    exact run_power st false hds
  | minus hE hds =>
    rename_i e ds
    refine ⟨true, some ds.reverse, .power, rfl, by simp, ?_⟩
    rw [run_cons, exp_step st hp hE]
    simp only [Option.bind_some]
    rw [run_cons]
    have s : step { st with mode := .number ⟨negative, wr, fro, false, some [], .exponent⟩ } '-' =
        some { st with mode := .number ⟨negative, wr, fro, true, some [], .sign⟩ } := by
      simp [step, stepNumber, numStep]
    rw [s]
    simp only [Option.bind_some]
    exact run_power st true hds

private theorem num_run {cs : List Char} {v : Value} (h : Number cs v) (st : State) (hm : st.mode = .value) :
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
  refine ⟨{ st with mode := .number ⟨negative, w.reverse, fr.map List.reverse, minus, pw, p'⟩ }, ?_, ?_⟩
  · rw [run_append, run_append, h1]
    simp only [Option.bind_some]
    rw [run_fraction st hp hf]
    simp only [Option.bind_some]
    exact h3
  · simp only [flush, hc, ite_true, deliver_mode]
    congr 2
    simp only [numValue, List.reverse_reverse, Option.map_map, Function.comp_def, hpw]
    simp

private theorem mem_eq_of_key {l : List (String × Value)} (h : (l.map (·.1)).Nodup) :
    ∀ {a b : String × Value}, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
  induction l with
  | nil => intro a b ha; cases ha
  | cons x l ih =>
    intro a b ha hb hab
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd hab.symm (h.1 b hb')
    · exact absurd hab (h.1 a ha')
    · exact ih h.2 ha' hb' hab

private theorem pairwise_sortMembers (ms : List (String × Value)) : (sortMembers ms).Pairwise (fun a b => a.1 ≤ b.1) :=
  (List.pairwise_mergeSort (le := fun a b : String × Value => decide (a.1 ≤ b.1))
    (fun _ _ _ hab hbc => decide_eq_true (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      rcases (Std.le_total : a.1 ≤ b.1 ∨ b.1 ≤ a.1) with h | h
      · simp [h]
      · simp [h]) ms).imp of_decide_eq_true

private theorem sortMembers_perm (ms : List (String × Value)) : (sortMembers ms).Perm ms := List.mergeSort_perm ms _

private theorem sortMembers_eq {ms sorted : List (String × Value)} (hperm : sorted.Perm ms)
    (hs : (sorted.map (·.1)).Pairwise (· < ·)) : sortMembers ms = sorted := by
  have hlt : sorted.Pairwise (fun a b => a.1 < b.1) := List.pairwise_map.mp hs
  have hnd : (sorted.map (·.1)).Nodup := hs.imp Std.ne_of_lt
  refine List.Perm.eq_of_pairwise (le := fun a b : String × Value => a.1 ≤ b.1) (fun a b ha hb hab hba => ?_)
    (pairwise_sortMembers ms) (hlt.imp Std.le_of_lt) ((sortMembers_perm ms).trans hperm.symm)
  have ha' : a ∈ sorted := hperm.symm.subset ((sortMembers_perm ms).subset ha)
  exact mem_eq_of_key hnd ha' hb (Std.le_antisymm hab hba)

private theorem depth_array (a : Array Value) : (Value.array a).depth = itemsDepth a.toList + 1 := by
  cases a
  rfl

private theorem depth_table (a : Array (String × Value)) : (Value.table a).depth = membersDepth a.toList + 1 := by
  cases a
  rfl

private theorem le_itemsDepth : ∀ {vs : List Value} {x : Value}, x ∈ vs → x.depth ≤ itemsDepth vs
  | v :: vs, x, h => by
    simp only [itemsDepth]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_itemsDepth h) (Nat.le_max_right _ _)

private theorem le_membersDepth : ∀ {ms : List (String × Value)}
    {x : String × Value}, x ∈ ms → x.2.depth ≤ membersDepth ms
  | (k, v) :: ms, x, h => by
    simp only [membersDepth]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_membersDepth h) (Nat.le_max_right _ _)

private theorem flush_sep {st₁ st₂ : State} (h : flush st₁ = some st₂) {a : List Char} (ha : Ws a) {c : Char}
    (hc : isNumberChar c = false) (t : List Char) : run st₁ (a ++ c :: t) = run st₂ (a ++ c :: t) := by
  cases a with
  | nil => exact run_flush h hc
  | cons x a => exact run_flush h (number_of_ws ((ws_iff.mp ha) x List.mem_cons_self))

private theorem deliver_array {st : State} {items : List Value} {fs : List Frame} (hf : st.frames = .array items :: fs)
    (v : Value) : deliver st v = ⟨st.budget, .array (v :: items) :: fs, st.result, .after⟩ := by
  rcases st with ⟨b, fs', r, m⟩
  simp only at hf
  subst hf
  rfl

private theorem deliver_table {st : State} {ms : List (String × Value)} {keys : Std.TreeSet String compare} {key : String}
    {fs : List Frame} (hf : st.frames = .table ms keys key :: fs) (v : Value) :
    deliver st v = ⟨st.budget, .table ((key, v) :: ms) keys key :: fs, st.result, .after⟩ := by
  rcases st with ⟨b, fs', r, m⟩
  simp only at hf
  subst hf
  rfl

private theorem deliver_reopen (st : State) (h : 0 < st.budget) (m : Mode) (v : Value) :
    deliver ⟨st.budget - 1 + 1, st.frames, st.result, m⟩ v = deliver st v := by
  rw [Nat.sub_add_cancel h]
  exact deliver_mode st m v

private theorem contains_insert_iff {keys : Std.TreeSet String compare} {ks : List String}
    (h : ∀ k, keys.contains k = true ↔ k ∈ ks) (key : String) :
    ∀ k, (keys.insert key).contains k = true ↔ k ∈ key :: ks := by
  intro k
  rw [Std.TreeSet.contains_insert, Bool.or_eq_true, h, List.mem_cons, beq_iff_eq, Std.compare_eq_iff_eq, eq_comm]

mutual

private theorem val_run : ∀ {cs : List Char} {v : Value}, Val cs v → ∀ (st : State), st.mode = .value →
    v.depth ≤ st.budget → ∃ st₁, run st cs = some st₁ ∧ flush st₁ = some (deliver st v)
  | _, _, .null, st, hm, _ => ⟨_, run_word st hm .null, flush_after (mode_deliver _ _)⟩
  | _, _, .true, st, hm, _ => ⟨_, run_word st hm .true, flush_after (mode_deliver _ _)⟩
  | _, _, .false, st, hm, _ => ⟨_, run_word st hm .false, flush_after (mode_deliver _ _)⟩
  | _, _, .number h, st, hm, _ => num_run h st hm
  | _, _, .string h, st, hm, _ => ⟨_, str_run h st hm, flush_after (mode_deliver _ _)⟩
  | _, _, .emptyArray (w := w) hw, st, hm, hd => by
    have hlt : 0 < st.budget := by
      rw [depth_array] at hd
      omega
    refine ⟨deliver st (.array #[]), ?_, flush_after (mode_deliver _ _)⟩
    have s : step st '[' = some { st with budget := st.budget - 1, frames := .array [] :: st.frames, mode := .value } := by
      simp [step, hm, stepValue, startValue, isWs, openFrame, hlt]
    rw [List.cons_append, run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_ws (Or.inl rfl) hw]
    simp [run_cons, step, stepValue, isWs, closeArray]
    exact deliver_reopen st hlt _ _
  | _, _, .array (a := a) (cs := cs) (b := b) (vs := vs) ha he hb, st, hm, hd => by
    have hlt : 0 < st.budget := by
      rw [depth_array] at hd
      omega
    refine ⟨deliver st (.array vs.toArray), ?_, flush_after (mode_deliver _ _)⟩
    have s : step st '[' = some { st with budget := st.budget - 1, frames := .array [] :: st.frames, mode := .value } := by
      simp [step, hm, stepValue, startValue, isWs, openFrame, hlt]
    rw [show ('[' :: a ++ cs ++ b ++ [']'] : List Char) = '[' :: (a ++ (cs ++ (b ++ [']']))) by simp, run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_ws (Or.inl rfl) ha]
    simp only [Option.bind_some]
    obtain ⟨st₁, h₁, h₂⟩ := elements_run he { st with budget := st.budget - 1, frames := .array [] :: st.frames, mode := .value }
      [] st.frames rfl rfl
      (fun x hx => by
        have := le_itemsDepth hx
        rw [depth_array] at hd
        simp at hd ⊢
        omega)
    rw [run_append, h₁]
    simp only [Option.bind_some]
    rw [flush_sep h₂ hb (c := ']') rfl [], run_append, run_ws (Or.inr (Or.inr (Or.inr rfl))) hb]
    simp [run_cons, step, stepAfter, isWs, closeArray]
    exact deliver_reopen st hlt _ _
  | _, _, .emptyTable (w := w) hw, st, hm, hd => by
    have hlt : 0 < st.budget := by
      rw [depth_table] at hd
      omega
    refine ⟨deliver st (.table #[]), ?_, flush_after (mode_deliver _ _)⟩
    have s : step st '{' = some { st with budget := st.budget - 1, frames := .table [] {} "" :: st.frames, mode := .key } := by
      simp [step, hm, stepValue, startValue, isWs, openFrame, hlt]
    rw [List.cons_append, run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_ws (Or.inr (Or.inl rfl)) hw]
    simp [run_cons, step, stepKey, isWs, closeTable, sortMembers]
    exact deliver_reopen st hlt _ _
  | _, _, .table (a := a) (cs := cs) (b := b) (ms := ms) (sorted := sorted) ha hms hb hperm hsorted, st, hm, hd => by
    have hlt : 0 < st.budget := by
      rw [depth_table] at hd
      omega
    have hnd : (ms.map (·.1)).Nodup := ((hperm.map (fun x : String × Value => x.1)).nodup_iff).mp
      (show (sorted.map (fun x : String × Value => x.1)).Nodup from hsorted.imp Std.ne_of_lt)
    refine ⟨deliver st (.table sorted.toArray), ?_, flush_after (mode_deliver _ _)⟩
    have s : step st '{' = some { st with budget := st.budget - 1, frames := .table [] {} "" :: st.frames, mode := .key } := by
      simp [step, hm, stepValue, startValue, isWs, openFrame, hlt]
    rw [show ('{' :: a ++ cs ++ b ++ ['}'] : List Char) = '{' :: (a ++ (cs ++ (b ++ ['}']))) by simp, run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_ws (Or.inr (Or.inl rfl)) ha]
    simp only [Option.bind_some]
    obtain ⟨st₁, keys', p', h₁, h₂, -⟩ := members_run hms
      { st with budget := st.budget - 1, frames := .table [] {} "" :: st.frames, mode := .key }
      [] {} "" st.frames rfl rfl (by simp) (by simpa using hnd)
      (fun x hx => by
        have := le_membersDepth (hperm.symm.subset hx)
        rw [depth_table] at hd
        simp at hd ⊢
        omega)
    rw [run_append, h₁]
    simp only [Option.bind_some]
    rw [flush_sep h₂ hb (c := '}') rfl [], run_append, run_ws (Or.inr (Or.inr (Or.inr rfl))) hb]
    simp [run_cons, step, stepAfter, isWs, closeTable, sortMembers_eq hperm hsorted]
    exact deliver_reopen st hlt _ _

private theorem elements_run : ∀ {cs : List Char} {vs : List Value}, Elements cs vs →
    ∀ (st : State) (items : List Value) (fs : List Frame), st.mode = .value → st.frames = .array items :: fs →
    (∀ x ∈ vs, x.depth ≤ st.budget) →
    ∃ st₁, run st cs = some st₁ ∧ flush st₁ = some ⟨st.budget, .array (vs.reverse ++ items) :: fs, st.result, .after⟩
  | _, _, .last hv, st, items, fs, hm, hf, hd => by
    obtain ⟨st₁, h₁, h₂⟩ := val_run hv st hm (hd _ List.mem_cons_self)
    exact ⟨st₁, h₁, by rw [h₂, deliver_array hf]; simp⟩
  | _, _, .cons (cs := cs) (a := a) (b := b) (rest := rest) (v := v) (vs := vs) hv ha hb hr, st, items, fs, hm, hf,
      hd => by
    obtain ⟨st₁, h₁, h₂⟩ := val_run hv st hm (hd _ List.mem_cons_self)
    rw [deliver_array hf] at h₂
    rw [show (cs ++ a ++ ',' :: b ++ rest : List Char) = cs ++ (a ++ ',' :: (b ++ rest)) by simp, run_append, h₁]
    simp only [Option.bind_some]
    rw [flush_sep h₂ ha (c := ',') rfl, run_append, run_ws (Or.inr (Or.inr (Or.inr rfl))) ha]
    simp only [Option.bind_some]
    have s : step ⟨st.budget, .array (v :: items) :: fs, st.result, .after⟩ ',' =
        some ⟨st.budget, .array (v :: items) :: fs, st.result, .value⟩ := by
      simp [step, stepAfter, isWs]
    rw [run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_ws (Or.inl rfl) hb]
    simp only [Option.bind_some]
    obtain ⟨st₄, h₄, h₅⟩ := elements_run hr ⟨st.budget, .array (v :: items) :: fs, st.result, .value⟩
      (v :: items) fs rfl
      rfl (fun x hx => by
        have := hd x (List.mem_cons_of_mem _ hx)
        simpa [hf] using this)
    exact ⟨st₄, h₄, by rw [h₅]; simp⟩

private theorem members_run : ∀ {cs : List Char} {ms : List (String × Value)}, Members cs ms →
    ∀ (st : State) (ms₀ : List (String × Value)) (keys : Std.TreeSet String compare) (pending : String) (fs : List Frame),
    st.mode = .key → st.frames = .table ms₀ keys pending :: fs →
    (∀ k, keys.contains k = true ↔ k ∈ ms₀.map (·.1)) → (ms.map (·.1) ++ ms₀.map (·.1)).Nodup →
    (∀ x ∈ ms, x.2.depth ≤ st.budget) →
    ∃ st₁ keys' pending', run st cs = some st₁ ∧
      flush st₁ = some ⟨st.budget, .table (ms.reverse ++ ms₀) keys' pending' :: fs, st.result, .after⟩ ∧
      (∀ k, keys'.contains k = true ↔ k ∈ (ms.reverse ++ ms₀).map (·.1))
  | _, _, .last (k := k) (a := a) (b := b) (cs := cs) (key := key) (v := v) hk ha hb hv, st, ms₀, keys, pending, fs,
      hm, hf, hkeys, hnd, hd => by
    have hnot : keys.contains key = false := by
      cases h : keys.contains key with
      | false => rfl
      | true =>
        have := (hkeys key).mp h
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons] at hnd
        exact absurd this hnd.1
    rw [show (k ++ a ++ ':' :: b ++ cs : List Char) = k ++ (a ++ ':' :: (b ++ cs)) by simp, run_append,
      key_run hk st hm hf hnot]
    simp only [Option.bind_some]
    rw [run_append, run_ws (Or.inr (Or.inr (Or.inl rfl))) ha]
    simp only [Option.bind_some]
    have s : step ⟨st.budget, .table ms₀ (keys.insert key) key :: fs, st.result, .colon⟩ ':' =
        some ⟨st.budget, .table ms₀ (keys.insert key) key :: fs, st.result, .value⟩ := by
      simp [step, stepColon, isWs]
    rw [run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_ws (Or.inl rfl) hb]
    simp only [Option.bind_some]
    obtain ⟨st₁, h₁, h₂⟩ := val_run hv ⟨st.budget, .table ms₀ (keys.insert key) key :: fs, st.result, .value⟩ rfl
      (by
        have := hd _ List.mem_cons_self
        simpa [hf] using this)
    refine ⟨st₁, keys.insert key, key, h₁, ?_, ?_⟩
    · rw [h₂, deliver_table rfl]
      simp
    · intro k'
      rw [contains_insert_iff hkeys key k']
      simp
  | _, _, .cons (k := k) (a := a) (b := b) (cs := cs) (c := c) (d := d) (rest := rest) (key := key) (v := v)
      (ms := ms) hk ha hb hv hc hd' hr, st, ms₀, keys, pending, fs, hm, hf, hkeys, hnd, hd => by
    have hnot : keys.contains key = false := by
      cases h : keys.contains key with
      | false => rfl
      | true =>
        have := (hkeys key).mp h
        simp only [List.map_cons, List.cons_append, List.nodup_cons] at hnd
        exact absurd (List.mem_append_right _ this) hnd.1
    rw [show (k ++ a ++ ':' :: b ++ cs ++ c ++ ',' :: d ++ rest : List Char) =
      k ++ (a ++ ':' :: (b ++ (cs ++ (c ++ ',' :: (d ++ rest))))) by simp, run_append, key_run hk st hm hf hnot]
    simp only [Option.bind_some]
    rw [run_append, run_ws (Or.inr (Or.inr (Or.inl rfl))) ha]
    simp only [Option.bind_some]
    have s : step ⟨st.budget, .table ms₀ (keys.insert key) key :: fs, st.result, .colon⟩ ':' =
        some ⟨st.budget, .table ms₀ (keys.insert key) key :: fs, st.result, .value⟩ := by
      simp [step, stepColon, isWs]
    rw [run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_ws (Or.inl rfl) hb]
    simp only [Option.bind_some]
    obtain ⟨st₁, h₁, h₂⟩ := val_run hv ⟨st.budget, .table ms₀ (keys.insert key) key :: fs, st.result, .value⟩ rfl
      (by
        have := hd _ List.mem_cons_self
        simpa [hf] using this)
    rw [deliver_table rfl] at h₂
    rw [run_append, h₁]
    simp only [Option.bind_some]
    rw [flush_sep h₂ hc (c := ',') rfl, run_append, run_ws (Or.inr (Or.inr (Or.inr rfl))) hc]
    simp only [Option.bind_some]
    have s2 : step ⟨st.budget, .table ((key, v) :: ms₀) (keys.insert key) key :: fs, st.result, .after⟩ ',' =
        some ⟨st.budget, .table ((key, v) :: ms₀) (keys.insert key) key :: fs, st.result, .key⟩ := by
      simp [step, stepAfter, isWs]
    rw [run_cons, s2]
    simp only [Option.bind_some]
    rw [run_append, run_ws (Or.inr (Or.inl rfl)) hd']
    simp only [Option.bind_some]
    obtain ⟨st₄, keys', p', h₄, h₅, h₆⟩ := members_run hr
      ⟨st.budget, .table ((key, v) :: ms₀) (keys.insert key) key :: fs, st.result, .key⟩ ((key, v) :: ms₀)
      (keys.insert key) key fs rfl rfl (contains_insert_iff hkeys key)
      (by
        simp only [List.map_cons, List.cons_append] at hnd
        simpa using List.perm_middle.nodup_iff.mpr hnd)
      (fun x hx => by
        have := hd x (List.mem_cons_of_mem _ hx)
        simpa [hf] using this)
    refine ⟨st₄, keys', p', h₄, by rw [h₅]; simp, fun k' => by rw [h₆ k']; simp⟩

end

private theorem text_run {d : Nat} {cs : List Char} {v : Value} (h : Text cs v) (hd : v.depth ≤ d) :
    (run (start d) cs).bind finish = some v := by
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := h
  rw [run_append, run_append, run_ws (Or.inl rfl) ha]
  simp only [Option.bind_some]
  obtain ⟨st₁, h₁, h₂⟩ := val_run hb (start d) rfl (by simpa [start] using hd)
  rw [h₁]
  simp only [Option.bind_some]
  cases c with
  | nil => simp [finish, h₂, done, deliver, start]
  | cons x c' =>
    rw [run_flush h₂ (number_of_ws ((ws_iff.mp hc) x List.mem_cons_self)),
      run_ws (Or.inr (Or.inr (Or.inr (mode_deliver _ _)))) hc]
    simp [finish, flush, done, deliver, start]

private def KeysOf (keys : Std.TreeSet String compare) (ks : List String) : Prop := ∀ k, keys.contains k = true ↔ k ∈ ks

private def ItemPos (items : List Value) (t : List Char) : Prop :=
  (items = [] ∧ ∃ a, t = '[' :: a ∧ Ws a) ∨
    ∃ a es b c, t = '[' :: a ++ es ++ b ++ ',' :: c ∧ Ws a ∧ Elements es items.reverse ∧ Ws b ∧ Ws c

private def ItemsAfter (items : List Value) (t : List Char) : Prop :=
  ∃ a es b, t = '[' :: a ++ es ++ b ∧ Ws a ∧ Elements es items.reverse ∧ Ws b

private def KeyPos (ms : List (String × Value)) (t : List Char) : Prop :=
  (ms = [] ∧ ∃ a, t = '{' :: a ∧ Ws a) ∨
    ∃ a mt b c, t = '{' :: a ++ mt ++ b ++ ',' :: c ∧ Ws a ∧ Members mt ms.reverse ∧ Ws b ∧ Ws c

private def ColonPos (ms : List (String × Value)) (key : String) (t : List Char) : Prop :=
  ∃ t₀ k b, t = t₀ ++ k ++ b ∧ KeyPos ms t₀ ∧ Str k key ∧ Ws b

private def MemberPos (ms : List (String × Value)) (key : String) (t : List Char) : Prop :=
  ∃ t₀ c, t = t₀ ++ ':' :: c ∧ ColonPos ms key t₀ ∧ Ws c

private def MembersAfter (ms : List (String × Value)) (t : List Char) : Prop :=
  ∃ a mt b, t = '{' :: a ++ mt ++ b ∧ Ws a ∧ Members mt ms.reverse ∧ Ws b

private def ItemsOk (budget n : Nat) (items : List Value) : Prop := ∀ x ∈ items, x.depth + n + 1 ≤ budget

private def MembersOk (budget n : Nat) (ms : List (String × Value)) : Prop :=
  (∀ x ∈ ms, x.2.depth + n + 1 ≤ budget) ∧ (ms.map (·.1)).Nodup

private def Outer (budget : Nat) : List Frame → Option Value → List Char → Prop
  | [], r, t => r = none ∧ Ws t
  | .array items :: fs, r, t => ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Outer budget fs r t₁ ∧ ItemsOk budget fs.length items ∧
      ItemPos items t₂
  | .table ms keys key :: fs, r, t => ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Outer budget fs r t₁ ∧ MembersOk budget fs.length ms ∧
      key ∉ ms.map (·.1) ∧ KeysOf keys (key :: ms.map (·.1)) ∧ MemberPos ms key t₂

private theorem outer_cast {B B' : Nat} {fs : List Frame} {r : Option Value} {t : List Char} (h : Outer B fs r t)
    (e : B = B') : Outer B' fs r t := e ▸ h

private theorem ws_append {a b : List Char} (ha : Ws a) (hb : Ws b) : Ws (a ++ b) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact ha c h
  · exact hb c h

private theorem ws_snoc {a : List Char} (ha : Ws a) {c : Char} (hc : isWs c = true) : Ws (a ++ [c]) :=
  ws_append ha (by simpa [Ws] using isWs_iff.mp hc)

private theorem ws_nil : Ws [] := fun _ h => by cases h

private theorem elements_snoc : ∀ {es : List Char} {xs : List Value}, Elements es xs → ∀ {b c vt : List Char}
    {v : Value},
    Ws b → Ws c → Val vt v → Elements (es ++ b ++ ',' :: c ++ vt) (xs ++ [v])
  | _, _, .last hx, _, _, _, _, hb, hc, hv => .cons hx hb hc (.last hv)
  | _, _, .cons (cs := cs) (a := a) (b := b') (rest := rest) hx ha hb' hr, b, c, vt, v, hb, hc, hv => by
    have := Elements.cons hx ha hb' (elements_snoc hr hb hc hv)
    simpa [List.append_assoc] using this

private theorem members_snoc : ∀ {mt : List Char} {ms : List (String × Value)}, Members mt ms →
    ∀ {c d k a b vt : List Char} {key : String} {v : Value}, Ws c → Ws d → Str k key → Ws a → Ws b → Val vt v →
      Members (mt ++ c ++ ',' :: d ++ k ++ a ++ ':' :: b ++ vt) (ms ++ [(key, v)])
  | _, _, .last hk' ha' hb' hv', _, _, _, _, _, _, _, _, hc, hd, hk, ha, hb, hv => by
    have := Members.cons hk' ha' hb' hv' hc hd (.last hk ha hb hv)
    simpa [List.append_assoc] using this
  | _, _, .cons hk' ha' hb' hv' hc' hd' hr, _, _, _, _, _, _, _, _, hc, hd, hk, ha, hb, hv => by
    have := Members.cons hk' ha' hb' hv' hc' hd' (members_snoc hr hc hd hk ha hb hv)
    simpa [List.append_assoc] using this

private theorem chars_append : ∀ {t held : List Char}, Chars t held → ∀ {t' held' : List Char}, Chars t' held' →
    Chars (t ++ t') (held ++ held')
  | _, _, .nil, _, _, h => h
  | _, _, .plain h1 h2 h3 ht, _, _, h => .plain h1 h2 h3 (chars_append ht h)
  | _, _, .escape he ht, _, _, h => .escape he (chars_append ht h)
  | _, _, .unicode hu hr ht, _, _, h => .unicode hu hr (chars_append ht h)
  | _, _, .surrogates hh h1 h2 hl h3 h4 ht, _, _, h => .surrogates hh h1 h2 hl h3 h4 (chars_append ht h)

private def hexOf (ds : List Char) : Option Nat := ds.foldlM (fun acc c => (hexValue? c).map (acc * 16 + ·)) 0

private def StrPre (tok held : List Char) : Escape → Prop
  | .none => Chars tok held.reverse
  | .backslash => ∃ t, tok = t ++ ['\\'] ∧ Chars t held.reverse
  | .unicode n code => ∃ t ds, tok = t ++ '\\' :: 'u' :: ds ∧ Chars t held.reverse ∧ hexOf ds = some code ∧
      ds.length = n ∧ n < 4 ∧ (n = 2 → ¬(0xDC ≤ code ∧ code ≤ 0xDF)) ∧ (n = 3 → ¬(0xDC ≤ code / 16 ∧ code / 16 ≤ 0xDF))
  | .high h => ∃ t ds, tok = t ++ '\\' :: 'u' :: ds ∧ Chars t held.reverse ∧ hexOf ds = some h ∧ ds.length = 4 ∧
      0xD800 ≤ h ∧ h < 0xDC00
  | .highBackslash h => ∃ t ds, tok = t ++ '\\' :: 'u' :: ds ++ ['\\'] ∧ Chars t held.reverse ∧ hexOf ds = some h ∧
      ds.length = 4 ∧ 0xD800 ≤ h ∧ h < 0xDC00
  | .low h n code => ∃ t ds ds', tok = t ++ '\\' :: 'u' :: ds ++ '\\' :: 'u' :: ds' ∧ Chars t held.reverse ∧
      hexOf ds = some h ∧ ds.length = 4 ∧ 0xD800 ≤ h ∧ h < 0xDC00 ∧ hexOf ds' = some code ∧ ds'.length = n ∧ n < 4 ∧
      (n = 1 → code = 0xD) ∧ (n = 2 → 0xDC ≤ code ∧ code ≤ 0xDF) ∧ (n = 3 → 0xDC ≤ code / 16 ∧ code / 16 ≤ 0xDF)

private def fracText : Option (List Char) → List Char
  | none => []
  | some f => '.' :: f.reverse

private def FracOk : Option (List Char) → Prop
  | none => True
  | some f => Digits f.reverse

private def NumPre (tok : List Char) (n : Num) : Prop :=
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

private def Inv (cs : List Char) (st : State) : Prop :=
  match st.mode, st.frames with
  | .value, fs => Outer (st.budget + fs.length) fs st.result cs
  | .literal w k, fs =>
    ∃ pre, cs = pre ++ w.chars.take k ∧ 0 < k ∧ k < w.chars.length ∧ Outer (st.budget + fs.length) fs st.result pre
  | .number n, fs => ∃ pre tok, cs = pre ++ tok ∧ Outer (st.budget + fs.length) fs st.result pre ∧ NumPre tok n
  | .string false held e, fs =>
    ∃ pre tok, cs = pre ++ '"' :: tok ∧ Outer (st.budget + fs.length) fs st.result pre ∧ StrPre tok held e
  | .string true held e, .table ms keys _ :: fs => ∃ pre t₀ tok, cs = pre ++ t₀ ++ '"' :: tok ∧
      Outer (st.budget + fs.length + 1) fs st.result pre ∧ MembersOk (st.budget + fs.length + 1) fs.length ms ∧
      KeysOf keys (ms.map (·.1)) ∧ KeyPos ms t₀ ∧ StrPre tok held e
  | .key, .table ms keys _ :: fs => ∃ pre t₀, cs = pre ++ t₀ ∧ Outer (st.budget + fs.length + 1) fs st.result pre ∧
      MembersOk (st.budget + fs.length + 1) fs.length ms ∧ KeysOf keys (ms.map (·.1)) ∧ KeyPos ms t₀
  | .colon, .table ms keys key :: fs => ∃ pre t₀, cs = pre ++ t₀ ∧ Outer (st.budget + fs.length + 1) fs st.result pre ∧
      MembersOk (st.budget + fs.length + 1) fs.length ms ∧ key ∉ ms.map (·.1) ∧
      KeysOf keys (key :: ms.map (·.1)) ∧ ColonPos ms key t₀
  | .after, [] => ∃ a vt v b, cs = a ++ vt ++ b ∧ st.result = some v ∧ Ws a ∧ Val vt v ∧ Ws b ∧ v.depth ≤ st.budget
  | .after, .array items :: fs => ∃ pre t₀, cs = pre ++ t₀ ∧ Outer (st.budget + fs.length + 1) fs st.result pre ∧
      ItemsOk (st.budget + fs.length + 1) fs.length items ∧ ItemsAfter items t₀
  | .after, .table ms keys _ :: fs => ∃ pre t₀, cs = pre ++ t₀ ∧ Outer (st.budget + fs.length + 1) fs st.result pre ∧
      MembersOk (st.budget + fs.length + 1) fs.length ms ∧ KeysOf keys (ms.map (·.1)) ∧ MembersAfter ms t₀
  | _, _ => False

private theorem elements_ne_nil {es : List Char} {xs : List Value} (h : Elements es xs) : xs ≠ [] := by
  cases h <;> simp

private theorem members_ne_nil {mt : List Char} {ms : List (String × Value)} (h : Members mt ms) : ms ≠ [] := by
  cases h <;> simp

private theorem itemsDepth_le {m b : Nat} (hm : m ≤ b) : ∀ {l : List Value},
    (∀ x ∈ l, x.depth + m ≤ b) → itemsDepth l + m ≤ b
  | [], _ => by simpa [itemsDepth] using hm
  | v :: l, h => by
    simp only [itemsDepth]
    have h1 := h v List.mem_cons_self
    have h2 := itemsDepth_le hm (l := l) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem membersDepth_le {m b : Nat} (hm : m ≤ b) :
    ∀ {l : List (String × Value)}, (∀ x ∈ l, x.2.depth + m ≤ b) → membersDepth l + m ≤ b
  | [], _ => by simpa [membersDepth] using hm
  | (k, v) :: l, h => by
    simp only [membersDepth]
    have h1 := h (k, v) List.mem_cons_self
    have h2 := membersDepth_le hm (l := l) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp at h1
    omega

private theorem sortMembers_lt {l : List (String × Value)} (h : (l.map (·.1)).Nodup) :
    ((sortMembers l).map (·.1)).Pairwise (· < ·) := by
  have hnd : ((sortMembers l).map (·.1)).Nodup := ((sortMembers_perm l).map
    (fun x : String × Value => x.1)).nodup_iff.mpr h
  have hle := pairwise_sortMembers l
  rw [List.pairwise_map]
  rw [List.Nodup, List.pairwise_map] at hnd
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ => Std.lt_of_le_of_ne h1 h2

private theorem itemPos_ws {items : List Value} {t : List Char} (h : ItemPos items t) {c : Char} (hc : isWs c = true) :
    ItemPos items (t ++ [c]) := by
  rcases h with ⟨rfl, a, rfl, ha⟩ | ⟨a, es, b, c', rfl, ha, he, hb, hc'⟩
  · exact Or.inl ⟨rfl, a ++ [c], by simp, ws_snoc ha hc⟩
  · exact Or.inr ⟨a, es, b, c' ++ [c], by simp, ha, he, hb, ws_snoc hc' hc⟩

private theorem keyPos_ws {ms : List (String × Value)} {t : List Char} (h : KeyPos ms t) {c : Char}
    (hc : isWs c = true) :
    KeyPos ms (t ++ [c]) := by
  rcases h with ⟨rfl, a, rfl, ha⟩ | ⟨a, mt, b, c', rfl, ha, hm, hb, hc'⟩
  · exact Or.inl ⟨rfl, a ++ [c], by simp, ws_snoc ha hc⟩
  · exact Or.inr ⟨a, mt, b, c' ++ [c], by simp, ha, hm, hb, ws_snoc hc' hc⟩

private theorem memberPos_ws {ms : List (String × Value)} {key : String} {t : List Char} (h : MemberPos ms key t)
    {c : Char}
    (hc : isWs c = true) : MemberPos ms key (t ++ [c]) := by
  obtain ⟨t₀, c', rfl, hcol, hc'⟩ := h
  exact ⟨t₀, c' ++ [c], by simp, hcol, ws_snoc hc' hc⟩

private theorem outer_ws {b : Nat} {fs : List Frame} {r : Option Value} {t : List Char} (h : Outer b fs r t) {c : Char}
    (hc : isWs c = true) : Outer b fs r (t ++ [c]) := by
  cases fs with
  | nil => exact ⟨h.1, ws_snoc h.2 hc⟩
  | cons f fs =>
    cases f with
    | array items =>
      obtain ⟨t₁, t₂, rfl, ho, hok, hpos⟩ := h
      exact ⟨t₁, t₂ ++ [c], by simp, ho, hok, itemPos_ws hpos hc⟩
    | table ms keys key =>
      obtain ⟨t₁, t₂, rfl, ho, hok, hnk, hk, hpos⟩ := h
      exact ⟨t₁, t₂ ++ [c], by simp, ho, hok, hnk, hk, memberPos_ws hpos hc⟩

private theorem deliver_inv {b : Nat} {fs : List Frame} {r : Option Value} {pre : List Char}
    (h : Outer (b + fs.length) fs r pre) {vt : List Char} {v : Value} (hv : Val vt v) (hd : v.depth ≤ b) (m : Mode) :
    Inv (pre ++ vt) (deliver ⟨b, fs, r, m⟩ v) := by
  cases fs with
  | nil =>
    obtain ⟨hr, hp⟩ := h
    subst hr
    exact ⟨pre, vt, v, [], by simp, rfl, hp, hv, ws_nil, by simpa using hd⟩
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
      · exact ⟨a, vt, [], by simp, ha, by simpa using Elements.last hv, ws_nil⟩
      · exact ⟨a, es ++ b' ++ ',' :: c ++ vt, [], by simp, ha, by simpa using elements_snoc he hb hc hv, ws_nil⟩
  | table ms keys key =>
    obtain ⟨t₁, t₂, rfl, ho, ⟨hdep, hnd⟩, hnk, hk, hpos⟩ := h
    refine ⟨t₁, t₂ ++ vt, by simp, ho, ⟨?_, ?_⟩, by simpa using hk, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [budget_deliver]
        omega
      · exact hdep x hx
    · simp only [List.map_cons]
      exact List.nodup_cons.mpr ⟨hnk, hnd⟩
    · obtain ⟨t₀, c, rfl, ⟨t₀', k, b', rfl, hkp, hks, hb'⟩, hc⟩ := hpos
      rcases hkp with ⟨rfl, a, rfl, ha⟩ | ⟨a, mt, b'', c'', rfl, ha, hm, hb'', hc''⟩
      · exact ⟨a, k ++ b' ++ ':' :: c ++ vt, [], by simp, ha, by simpa using Members.last hks hb' hc hv, ws_nil⟩
      · exact ⟨a, mt ++ b'' ++ ',' :: c'' ++ k ++ b' ++ ':' :: c ++ vt, [], by simp, ha,
          by simpa using members_snoc hm hb'' hc'' hks hb' hc hv, ws_nil⟩

private theorem deliver_inv' {b : Nat} {fs : List Frame} {r : Option Value} {pre t : List Char}
    (h : Outer (b + fs.length) fs r pre) {v : Value} (hv : Val t v) (hd : v.depth ≤ b) (m : Mode) {cs : List Char}
    (hcs : cs = pre ++ t) :
    Inv cs (deliver ⟨b, fs, r, m⟩ v) := by
  subst hcs
  exact deliver_inv h hv hd m

private theorem inv_after_ws {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char}
    (h : Inv cs ⟨b, fs, r, .after⟩) (hc : isWs c = true) : Inv (cs ++ [c]) ⟨b, fs, r, .after⟩ := by
  cases fs with
  | nil =>
    obtain ⟨a, vt, v, w, rfl, hr, ha, hv, hw, hd⟩ := h
    exact ⟨a, vt, v, w ++ [c], by simp, hr, ha, hv, ws_snoc hw hc, hd⟩
  | cons f fs =>
    cases f with
    | array items =>
      obtain ⟨pre, t₀, rfl, ho, hok, a, es, b', rfl, ha, he, hb'⟩ := h
      exact ⟨pre, '[' :: a ++ es ++ (b' ++ [c]), by simp, ho, hok, a, es, b' ++ [c], rfl, ha, he, ws_snoc hb' hc⟩
    | table ms keys key =>
      obtain ⟨pre, t₀, rfl, ho, hok, hk, a, mt, b', rfl, ha, hm, hb'⟩ := h
      exact ⟨pre, '{' :: a ++ mt ++ (b' ++ [c]), by simp, ho, hok, hk, a, mt, b' ++ [c], rfl, ha, hm,
        ws_snoc hb' hc⟩

private theorem inv_after_comma_array {cs : List Char} {b : Nat} {items : List Value} {fs : List Frame}
    {r : Option Value}
    (h : Inv cs ⟨b, .array items :: fs, r, .after⟩) : Inv (cs ++ [',']) ⟨b, .array items :: fs, r, .value⟩ := by
  obtain ⟨pre, t₀, rfl, ho, hok, a, es, b', rfl, ha, he, hb'⟩ := h
  exact ⟨pre, '[' :: a ++ es ++ b' ++ [','], by simp, ho, hok, Or.inr ⟨a, es, b', [], rfl, ha, he, hb', ws_nil⟩⟩

private theorem inv_after_comma_table {cs : List Char} {b : Nat} {ms : List (String × Value)}
    {keys : Std.TreeSet String compare}
    {key : String} {fs : List Frame} {r : Option Value} (h : Inv cs ⟨b, .table ms keys key :: fs, r, .after⟩) :
    Inv (cs ++ [',']) ⟨b, .table ms keys key :: fs, r, .key⟩ := by
  obtain ⟨pre, t₀, rfl, ho, hok, hk, a, mt, b', rfl, ha, hm, hb'⟩ := h
  exact ⟨pre, '{' :: a ++ mt ++ b' ++ [','], by simp, ho, hok, hk, Or.inr ⟨a, mt, b',
    [], rfl, ha, hm, hb', ws_nil⟩⟩

private theorem inv_close_array {cs : List Char} {b : Nat} {items : List Value} {fs : List Frame} {r : Option Value}
    (h : Inv cs ⟨b, .array items :: fs, r, .after⟩) (m : Mode) :
    Inv (cs ++ [']']) (deliver ⟨b + 1, fs, r, m⟩ (.array items.reverse.toArray)) := by
  dsimp only [Inv] at h
  obtain ⟨pre, t₀, rfl, ho, hok, a, es, b', rfl, ha, he, hb'⟩ := h
  refine deliver_inv' (by rwa [Nat.add_right_comm]) (Val.array ha he hb') ?_ m (by simp)
  rw [depth_array]
  have := itemsDepth_le (m := fs.length + 1) (b := b + fs.length + 1) (by omega) (l := items.reverse)
    (fun x hx => by have := hok x (List.mem_reverse.mp hx); omega)
  simp
  omega

private theorem inv_close_table {cs : List Char} {b : Nat} {ms : List (String × Value)} {keys : Std.TreeSet String compare}
    {key : String} {fs : List Frame} {r : Option Value} (h : Inv cs ⟨b, .table ms keys key :: fs, r, .after⟩)
      (m : Mode) :
    Inv (cs ++ ['}']) (deliver ⟨b + 1, fs, r, m⟩ (.table (sortMembers ms.reverse).toArray)) := by
  dsimp only [Inv] at h
  obtain ⟨pre, t₀, rfl, ho, ⟨hdep, hnd⟩, hk, a, mt, b', rfl, ha, hm, hb'⟩ := h
  have hnd' : (ms.reverse.map (·.1)).Nodup := by
    rw [List.map_reverse]
    exact (List.reverse_perm _).nodup_iff.mpr hnd
  refine deliver_inv' (by rwa [Nat.add_right_comm]) (Val.table ha hm hb' (sortMembers_perm _) (sortMembers_lt hnd'))
    ?_ m (by simp)
  rw [depth_table]
  have := membersDepth_le (m := fs.length + 1) (b := b + fs.length + 1) (by omega) (l := sortMembers ms.reverse)
    (fun x hx => by
      have := hdep x (List.mem_reverse.mp ((sortMembers_perm _).subset hx))
      omega)
  simp
  omega

private theorem after_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char} {st' : State}
    (h : Inv cs ⟨b, fs, r, .after⟩) (hs : stepAfter ⟨b, fs, r, .after⟩ c = some st') : Inv (cs ++ [c]) st' := by
  by_cases hc : isWs c = true
  · simp [stepAfter, hc] at hs
    subst hs
    exact inv_after_ws h hc
  · cases fs with
    | nil => simp [stepAfter, hc] at hs
    | cons f fs =>
      cases f with
      | array items =>
        by_cases h1 : c = ','
        · subst h1
          simp [stepAfter, isWs] at hs
          subst hs
          exact inv_after_comma_array h
        · by_cases h2 : c = ']'
          · subst h2
            simp [stepAfter, closeArray, isWs] at hs
            subst hs
            exact inv_close_array h .after
          · simp [stepAfter, hc, h1, h2] at hs
      | table ms keys key =>
        by_cases h1 : c = ','
        · subst h1
          simp [stepAfter, isWs] at hs
          subst hs
          exact inv_after_comma_table h
        · by_cases h2 : c = '}'
          · subst h2
            simp [stepAfter, closeTable, isWs] at hs
            subst hs
            exact inv_close_table h .after
          · simp [stepAfter, hc, h1, h2] at hs

private theorem hexOf_snoc (ds : List Char) (c : Char) :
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

private theorem four_of_length {ds : List Char} (h : ds.length = 4) : ∃ a b c d, ds = [a, b, c, d] := by
  match ds, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

private theorem hex4_of_hexOf {a b c d : Char} {u : Nat} (h : hexOf
    [a, b, c, d] = some u) : hex4? a b c d = some u := by
  simp only [hexOf, List.foldlM_cons, List.foldlM_nil] at h
  unfold hex4?
  cases ha : hexValue? a <;> cases hb : hexValue? b <;> cases hc : hexValue? c <;> cases hd : hexValue? d <;>
    simp_all [bind, Option.bind, pure]
  omega

private theorem strPre_step {tok held : List Char} {e : Escape} {c : Char} {held' : List Char} {e' : Escape}
    (h : StrPre tok held e) (hq : e = .none → c ≠ '"') (hs : strStep held e c = some (held', e')) :
    StrPre (tok ++ [c]) held' e' := by
  cases e with
  | none =>
    have hq' := hq rfl
    by_cases h1 : c = '\\'
    · subst h1
      simp [strStep] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨tok, rfl, h⟩
    · by_cases h2 : c.toNat < 0x20
      · simp [strStep, h1, h2] at hs
      · simp [strStep, h1, h2] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have := chars_append h (Chars.plain (Nat.le_of_not_lt h2) hq' h1 Chars.nil)
        simpa [StrPre] using this
  | backslash =>
    obtain ⟨t, rfl, ht⟩ := h
    by_cases h1 : c = 'u'
    · subst h1
      simp [strStep] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨t, [], by simp, ht, rfl, rfl, by omega, by omega, by omega⟩
    · simp only [strStep, h1, ite_false] at hs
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
    | none => simp [strStep, hx] at hs
    | some x =>
      have hxl := hexValue_lt hx
      have hds' : hexOf (ds ++ [c]) = some (code * 16 + x) := by simp [hexOf_snoc, hds, hx]
      simp only [strStep, hx] at hs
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
      simp [strStep] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨t, ds, by simp, ht, hds, hlen, h1, h2⟩
    · simp [strStep, k] at hs
  | highBackslash h =>
    obtain ⟨t, ds, rfl, ht, hds, hlen, h1, h2⟩ := h
    by_cases k : c = 'u'
    · subst k
      simp [strStep] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨t, ds, [], by simp, ht, hds, hlen, h1, h2, rfl, rfl, by omega, by omega, by omega, by omega⟩
    · simp [strStep, k] at hs
  | low h n code =>
    obtain ⟨t, ds, ds', rfl, ht, hds, hlen, h1, h2, hds2, hlen', hn, q1, q2, q3⟩ := h
    have hb := hexOf_lt hds2
    cases hx : hexValue? c with
    | none => simp [strStep, hx] at hs
    | some x =>
      have hxl := hexValue_lt hx
      have hds'' : hexOf (ds' ++ [c]) = some (code * 16 + x) := by simp [hexOf_snoc, hds2, hx]
      simp only [strStep, hx] at hs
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

private theorem numStep_stop {n : Num} {c : Char} (h : numStep n c = .stop) : canEnd n.phase = true := by
  unfold numStep at h
  cases hp : n.phase <;> simp only [hp] at h <;> first
    | rfl
    | (repeat' split at h) <;> cases h

private theorem numPre_number {tok : List Char} {n : Num} (h : NumPre tok n) (hc : canEnd n.phase = true) :
    Number tok (numValue n) := by
  obtain ⟨body, rfl, hph⟩ := h
  cases hp : n.phase <;> rw [hp] at hph <;> simp [canEnd, hp] at hc
  · obtain ⟨rfl, hw, hf, hpw, -⟩ := hph
    exact ⟨n.negative, ['0'], [], [], none, none, by simp, whole_single (by decide), .none, .none,
      by simp [numValue, hw, hf, hpw]⟩
  · obtain ⟨rfl, hw, -, hf, hpw, -⟩ := hph
    exact ⟨n.negative, n.whole.reverse, [], [], none, none, by simp, hw, .none, .none, by simp [numValue, hf, hpw]⟩
  · obtain ⟨f, hf, rfl, hw, hd, hpw, -⟩ := hph
    exact ⟨n.negative, n.whole.reverse, fracText n.fraction, [], n.fraction.map List.reverse, none, by simp,
      hw, fraction_of_fracOk (by rw [hf]; exact hd), .none, by simp [numValue, hpw]⟩
  · obtain ⟨e, s, p, he, hs, hpw, rfl, hw, hfr, hd⟩ := hph
    rcases hs with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · exact ⟨n.negative, n.whole.reverse, fracText n.fraction, e :: p.reverse, n.fraction.map List.reverse,
        some (digitsValue p.reverse), by simp, hw, fraction_of_fracOk hfr, .plain he hd,
        by simp [numValue, hpw, hm]⟩
    · exact ⟨n.negative, n.whole.reverse, fracText n.fraction, e :: '+' :: p.reverse, n.fraction.map List.reverse,
        some (digitsValue p.reverse), by simp, hw, fraction_of_fracOk hfr, .plus he hd,
        by simp [numValue, hpw, hm]⟩
    · exact ⟨n.negative, n.whole.reverse, fracText n.fraction, e :: '-' :: p.reverse, n.fraction.map List.reverse,
        some (-(digitsValue p.reverse : Int)), by simp, hw, fraction_of_fracOk hfr, .minus he hd,
        by simp [numValue, hpw, hm]⟩

private theorem exp_cases {c : Char} (h : isExp c = true) : c = 'e' ∨ c = 'E' := by
  simpa [isExp] using h

private theorem numPre_step {tok : List Char} {n n' : Num} {c : Char} (h : NumPre tok n) (hs : numStep n c = .next n') :
    NumPre (tok ++ [c]) n' := by
  obtain ⟨body, rfl, hph⟩ := h
  unfold numStep at hs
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

private theorem val_word (w : Word) : Val w.chars w.value := by
  cases w
  · exact .null
  · exact .true
  · exact .false

private theorem depth_word (w : Word) : w.value.depth = 0 := by cases w <;> rfl

private theorem depth_numberOf (negative : Bool) (whole : List Char) (fraction : Option (List Char))
    (exponent : Option Int) :
    (numberOf negative whole fraction exponent).depth = 0 := by
  unfold numberOf
  split <;> rfl

private theorem keysOf_empty : KeysOf {} [] := by
  intro k
  simp

private theorem itemsOk_nil {b n : Nat} : ItemsOk b n [] := fun _ hx => by cases hx

private theorem membersOk_nil {b n : Nat} : MembersOk b n [] := by
  constructor <;> simp

private theorem literal_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {w : Word} {k : Nat}
    {c : Char}
    {st' : State} (h : Inv cs ⟨b, fs, r, .literal w k⟩) (hs : stepLiteral ⟨b, fs, r, .literal w k⟩ w k c = some st') :
    Inv (cs ++ [c]) st' := by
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

private theorem value_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char} {st' : State}
    (h : Outer (b + fs.length) fs r cs) (hs : stepValue ⟨b, fs, r, .value⟩ c = some st') : Inv (cs ++ [c]) st' := by
  unfold stepValue at hs
  split at hs
  · rename_i hc
    cases hs
    exact outer_ws h hc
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
        exact ⟨cs, [], rfl, h, Chars.nil⟩
      by_cases h5 : c = '['
      · subst h5
        simp [openFrame] at hs
        obtain ⟨hlt, rfl⟩ := hs
        exact ⟨cs, ['['], rfl, outer_cast h (by simp only [List.length_cons]; omega), itemsOk_nil,
          Or.inl ⟨rfl, [], rfl, ws_nil⟩⟩
      by_cases h6 : c = '{'
      · subst h6
        simp [openFrame] at hs
        obtain ⟨hlt, rfl⟩ := hs
        exact ⟨cs, ['{'], rfl, outer_cast h (by simp only; omega), membersOk_nil, keysOf_empty,
          Or.inl ⟨rfl, [], rfl, ws_nil⟩⟩
      by_cases h7 : c = '-'
      · subst h7
        simp [startNumber] at hs
        subst hs
        exact ⟨cs, ['-'], rfl, h, [], by simp, rfl, rfl, rfl, rfl, rfl⟩
      by_cases h8 : c = '0'
      · subst h8
        simp [startNumber] at hs
        subst hs
        exact ⟨cs, ['0'], rfl, h, ['0'], by simp, rfl, rfl, rfl, rfl, rfl⟩
      by_cases h9 : c.isDigit = true
      · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, startNumber] at hs
        subst hs
        exact ⟨cs, [c], rfl, h, [c], by simp, rfl, whole_single h9, by simpa using h8, rfl, rfl, rfl⟩
      · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9] at hs

private theorem key_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char} {st' : State}
    (h : Inv cs ⟨b, fs, r, .key⟩) (hs : stepKey ⟨b, fs, r, .key⟩ c = some st') : Inv (cs ++ [c]) st' := by
  match fs, h with
  | .table ms keys key :: fs', h =>
    obtain ⟨pre, t₀, rfl, ho, hok, hk, hkp⟩ := h
    unfold stepKey at hs
    split at hs
    · rename_i hc
      cases hs
      exact ⟨pre, t₀ ++ [c], by simp, ho, hok, hk, keyPos_ws hkp hc⟩
    · split at hs
      · rename_i _ hc
        subst hc
        cases hs
        exact ⟨pre, t₀, [], by simp, ho, hok, hk, hkp, Chars.nil⟩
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
            · have e : (Value.table (sortMembers ([] : List (String × Value)).reverse).toArray) = .table #[] := by
                simp [sortMembers]
              rw [e]
              exact deliver_inv' (outer_cast ho (by dsimp only; omega)) (Val.emptyTable ha)
                (by rw [depth_table]; simp [membersDepth]) _ (by simp)
            · exact absurd rfl (members_ne_nil hm)
          · cases hs
        · cases hs

private theorem colon_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char} {st' : State}
    (h : Inv cs ⟨b, fs, r, .colon⟩) (hs : stepColon ⟨b, fs, r, .colon⟩ c = some st') : Inv (cs ++ [c]) st' := by
  match fs, h with
  | .table ms keys key :: fs', h =>
    obtain ⟨pre, t₀, rfl, ho, hok, hnk, hk, t₁, k, b', rfl, hkp, hks, hb'⟩ := h
    unfold stepColon at hs
    split at hs
    · rename_i hc
      cases hs
      exact ⟨pre, t₁ ++ k ++ (b' ++ [c]), by simp, ho, hok, hnk, hk, t₁, k, b' ++ [c], rfl, hkp, hks,
        ws_snoc hb' hc⟩
    · split at hs
      · rename_i _ hc
        subst hc
        cases hs
        exact ⟨pre, t₁ ++ k ++ b' ++ [':'], by simp, ho, hok, hnk, hk, t₁ ++ k ++ b', [], by simp,
          ⟨t₁, k, b', rfl, hkp, hks, hb'⟩, ws_nil⟩
      · cases hs

private theorem string_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {key : Bool}
    {held : List Char}
    {e : Escape} {c : Char} {st' : State} (h : Inv cs ⟨b, fs, r, .string key held e⟩)
    (hs : stepString ⟨b, fs, r, .string key held e⟩ key held e c = some st') : Inv (cs ++ [c]) st' := by
  have cont : ∀ {held' : List Char} {e' : Escape}, (e = .none → c ≠ '"') → strStep held e c = some (held', e') →
      st' = { budget := b, frames := fs, result := r, mode := .string key held' e' } → Inv (cs ++ [c]) st' := by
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
      (strStep held e c).map (fun p =>
        ({ budget := b, frames := fs, result := r, mode := .string key p.1 p.2 } : State)) =
        some st' → Inv (cs ++ [c]) st' := by
    intro hq hm
    cases hstr : strStep held e c with
    | none => simp [hstr] at hm
    | some p =>
      simp [hstr] at hm
      exact cont hq hstr hm.symm
  cases e with
  | none =>
    simp only [stepString] at hs
    split at hs
    · rename_i hc
      subst hc
      cases key with
      | false =>
        simp only [closeString, Bool.false_eq_true, ite_false, Option.some.injEq] at hs
        subst hs
        obtain ⟨pre, tok, rfl, ho, hp⟩ := h
        exact deliver_inv' ho (Val.string ⟨tok, held.reverse, rfl, hp, rfl⟩) (by simp [Value.depth]) _ (by simp)
      | true =>
        cases fs with
        | nil => exact absurd h id
        | cons f fs' =>
        cases f with
        | array items => exact absurd h id
        | table ms keys pk =>
          obtain ⟨pre, t₀, tok, rfl, ho, hok, hk, hkp, hp⟩ := h
          simp only [closeString, ite_true, closeKey] at hs
          split at hs
          · cases hs
          · rename_i hnc
            cases hs
            have hnk : String.ofList held.reverse ∉ ms.map (·.1) := fun hm => hnc ((hk _).mpr hm)
            exact ⟨pre, t₀ ++ ('"' :: tok ++ ['"']), by simp, ho, hok, hnk,
              contains_insert_iff hk _, t₀, '"' :: tok ++ ['"'], [], by simp, hkp,
              ⟨tok, held.reverse, rfl, hp, rfl⟩, ws_nil⟩
    · rename_i hc
      exact viaStep (fun _ => hc) hs
  | _ => exact viaStep (fun h => by cases h) hs

private theorem after_inv' {cs : List Char} {st st' : State} {c : Char} (hm : st.mode = .after) (h : Inv cs st)
    (hs : stepAfter st c = some st') : Inv (cs ++ [c]) st' := by
  rcases st with ⟨b, fs, r, m⟩
  simp only at hm
  subst hm
  exact after_inv h hs

private theorem number_inv {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {n : Num} {c : Char}
    {st' : State}
    (h : Inv cs ⟨b, fs, r, .number n⟩) (hs : stepNumber ⟨b, fs, r, .number n⟩ n c = some st') :
    Inv (cs ++ [c]) st' := by
  obtain ⟨pre, tok, rfl, ho, hp⟩ := h
  unfold stepNumber at hs
  split at hs
  · rename_i n' hn
    cases hs
    exact ⟨pre, tok ++ [c], by simp, ho, numPre_step hp hn⟩
  · rename_i hn
    have hv := Val.number (numPre_number hp (numStep_stop hn))
    have hd := deliver_inv ho hv (by simp [numValue, depth_numberOf]) (.number n)
    exact after_inv' (mode_deliver _ _) hd hs
  · cases hs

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

private theorem run_inv : ∀ {cs pre : List Char} {st st' : State}, Inv pre st → run st cs = some st' → Inv
    (pre ++ cs) st'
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

@[simp] private theorem length_deliver (st : State) (v : Value) : (deliver st v).frames.length = st.frames.length := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

private def Bound (st : State) : Nat := st.budget + st.frames.length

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

private theorem bound_startValue {st st' : State} {c : Char} (h : startValue st c = some st') : Bound st' = Bound st := by
  unfold startValue at h
  repeat' split at h
  all_goals first | (cases h; rfl) | exact bound_openFrame h | cases h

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

private theorem bound_closeString {st st' : State} {key : Bool} {held : List Char}
    (h : closeString st key held = some st') : Bound st' = Bound st := by
  unfold closeString closeKey at h
  repeat' split at h
  all_goals first | (cases h; simp_all [Bound]) | (cases h; rfl) | cases h

private theorem bound_map_string {st st' : State} {key : Bool} {x : Option (List Char × Escape)}
    (h : x.map (fun p => ({ st with mode := .string key p.1 p.2 } : State)) = some st') : Bound st' = Bound st := by
  cases x with
  | none => cases h
  | some p =>
    cases h
    rfl

private theorem bound_stepString {st st' : State} {key : Bool} {held : List Char} {e : Escape} {c : Char}
    (h : stepString st key held e c = some st') : Bound st' = Bound st := by
  unfold stepString at h
  cases e
  all_goals simp only at h
  · split at h
    · exact bound_closeString h
    · exact bound_map_string h
  all_goals exact bound_map_string h

private theorem bound_stepNumber {st st' : State} {n : Num} {c : Char} (h : stepNumber st n c = some st') :
    Bound st' = Bound st := by
  unfold stepNumber stopNumber at h
  split at h
  · cases h
    rfl
  · have := bound_stepAfter h
    simpa [Bound] using this
  · cases h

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

private theorem run_bound : ∀ {cs : List Char} {st st' : State}, run st cs = some st' → Bound st' = Bound st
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
      split at h
      · cases f <;> simp [deliver, done] at h
      · simp at h
    | _ => cases f <;> simp [finish, flush, done] at h

private theorem finish_inv {cs : List Char} {st : State} {v : Value} (h : Inv cs st) (hf : finish st = some v) :
    Text cs v ∧ v.depth ≤ st.budget := by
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
    split at hf
    · rename_i hc
      obtain ⟨pre, tok, rfl, ho, hp⟩ := h
      cases fs with
      | nil =>
        obtain ⟨hr, hpre⟩ := ho
        simp [done, deliver] at hf
        subst hf
        exact ⟨⟨pre, tok, [], by simp, hpre, Val.number (numPre_number hp hc), ws_nil⟩,
          by simp [numValue, depth_numberOf]⟩
      | cons f fs => cases f <;> simp [done, deliver] at hf
    · simp at hf
  | _ => simp [finish, flush, done] at hf

private def closer : Frame → Char
  | .array _ => ']'
  | .table _ _ _ => '}'

private theorem closer_number (f : Frame) : isNumberChar (closer f) = false := by
  cases f <;> rfl

private theorem run_close : ∀ (fs : List Frame) (f : Frame) (b : Nat) (r : Option Value),
    ∃ v, run ⟨b, f :: fs, r, .after⟩ ((f :: fs).map closer) = some ⟨b + fs.length + 1, [], some v, .after⟩
  | fs, f, b, r => by
    induction fs generalizing f b r with
    | nil =>
      cases f with
      | array items =>
        exact ⟨.array items.reverse.toArray, by simp [closer, run_cons, step, stepAfter, isWs, closeArray, deliver]⟩
      | table ms keys key =>
        exact ⟨.table (sortMembers ms.reverse).toArray, by simp
          [closer, run_cons, step, stepAfter, isWs, closeTable, deliver]⟩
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
        simp only [closer, step, stepAfter, isWs, closeArray]
        simp only [Char.reduceEq, ite_false, ite_true]
        rw [hd, List.map_cons, ← hc, ← List.map_cons]
        exact hv
      | table ms keys k =>
        obtain ⟨f'', hc, hd⟩ := key (.table (sortMembers ms.reverse).toArray)
        obtain ⟨v, hv⟩ := ih f'' (b + 1) r
        refine ⟨v, ?_⟩
        rw [List.map_cons, run_cons, hlen]
        simp only [closer, step, stepAfter, isWs, closeTable]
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

private def strRun (held : List Char) (e : Escape) (cs : List Char) : Option (List Char × Escape) :=
  cs.foldlM (fun p c => strStep p.1 p.2 c) (held, e)

private theorem step_string_noquote {b : Nat} {fs : List Frame} {r : Option Value} {key : Bool} {held : List Char}
    {e : Escape} {c : Char} (hq : c ≠ '"') :
    step ⟨b, fs, r, .string key held e⟩ c = (strStep held e c).map fun p => ⟨b, fs, r, .string key p.1 p.2⟩ := by
  cases e <;> simp [step, stepString, hq]

private theorem run_strRun {b : Nat} {fs : List Frame} {r : Option Value} {key : Bool} :
    ∀ {ext held : List Char} {e : Escape} {held' : List Char} {e' : Escape}, (∀ c ∈ ext, c ≠ '"') →
      strRun held e ext = some (held', e') → run ⟨b, fs, r, .string key held e⟩ ext = some
        ⟨b, fs, r, .string key held' e'⟩
  | [], held, e, held', e', _, h => by
    simp [strRun] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | c :: ext, held, e, held', e', hq, h => by
    simp only [strRun, List.foldlM_cons] at h
    cases hs : strStep held e c with
    | none => simp [hs] at h
    | some p =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
      rw [run_cons, step_string_noquote (hq c List.mem_cons_self), hs]
      simp only [Option.map_some, Option.bind_some]
      exact run_strRun (fun x hx => hq x (List.mem_cons_of_mem _ hx)) h

private theorem strRun_plain : ∀ (n : Nat) (held : List Char),
    strRun held .none (List.replicate n 'a') = some (List.replicate n 'a' ++ held, .none)
  | 0, held => rfl
  | n + 1, held => by
    have h1 : strRun held .none (List.replicate (n + 1) 'a') = strRun ('a' :: held) .none (List.replicate n 'a') := by
      simp only [strRun, List.replicate_succ, List.foldlM_cons]
      rfl
    rw [h1, strRun_plain n ('a' :: held)]
    simp [List.replicate_succ']

private theorem strPre_close {tok held : List Char} {e : Escape} (h : StrPre tok held e) :
    ∃ ext held', (∀ c ∈ ext, c ≠ '"') ∧ strRun held e ext = some (held', .none) := by
  cases e with
  | none => exact ⟨[], held, by simp, rfl⟩
  | backslash => exact ⟨['n'], _, by decide, by simp [strRun, strStep, unescape?] <;> rfl⟩
  | unicode n code =>
    obtain ⟨t, ds, -, -, hds, hlen, hn, h2, h3⟩ := h
    have hb := hexOf_lt hds
    rw [hlen] at hb
    match n, hn, hlen, hb, h2, h3 with
    | 0, _, hlen, hb, _, _ =>
      have : code = 0 := by simp at hb; omega
      subst this
      exact ⟨['0', '0', '0', '0'], _, by decide, by simp [strRun, strStep, hexValue?] <;> rfl⟩
    | 1, _, _, hb, _, _ =>
      simp at hb
      have k1 : ¬(220 ≤ code * 16 ∧ code * 16 ≤ 223) := by omega
      have k2 : ¬(55296 ≤ code * 16 * 16 * 16 ∧ code * 16 * 16 * 16 < 56320) := by omega
      exact ⟨['0', '0', '0'], _, by decide, by simp [strRun, strStep, hexValue?, k1, k2] <;> rfl⟩
    | 2, _, _, hb, h2, _ =>
      simp at hb
      have k0 := h2 rfl
      by_cases hh : 55296 ≤ code * 16 * 16 ∧ code * 16 * 16 < 56320
      · exact ⟨['0', '0', '\\', 'u', 'd', 'c', '0', '0'], _, by decide,
          by simp [strRun, strStep, hexValue?, hh] <;> rfl⟩
      · exact ⟨['0', '0'], _, by decide, by simp [strRun, strStep, hexValue?, hh] <;> rfl⟩
    | 3, _, _, hb, _, h3 =>
      simp at hb
      have k0 := h3 rfl
      by_cases hh : 55296 ≤ code * 16 ∧ code * 16 < 56320
      · exact ⟨['0', '\\', 'u', 'd', 'c', '0', '0'], _, by decide, by simp [strRun, strStep, hexValue?, hh] <;> rfl⟩
      · exact ⟨['0'], _, by decide, by simp [strRun, strStep, hexValue?, hh] <;> rfl⟩
  | high h =>
    exact ⟨['\\', 'u', 'd', 'c', '0', '0'], _, by decide, by simp [strRun, strStep, hexValue?] <;> rfl⟩
  | highBackslash h =>
    exact ⟨['u', 'd', 'c', '0', '0'], _, by decide, by simp [strRun, strStep, hexValue?] <;> rfl⟩
  | low h n code =>
    obtain ⟨t, ds, ds', -, -, -, -, -, -, hds', hlen', hn, q1, q2, q3⟩ := h
    have hb := hexOf_lt hds'
    rw [hlen'] at hb
    match n, hn, hb, q1, q2, q3 with
    | 0, _, hb, _, _, _ =>
      have : code = 0 := by simp at hb; omega
      subst this
      exact ⟨['d', 'c', '0', '0'], _, by decide, by simp [strRun, strStep, hexValue?] <;> rfl⟩
    | 1, _, _, q1, _, _ =>
      have := q1 rfl
      subst this
      exact ⟨['c', '0', '0'], _, by decide, by simp [strRun, strStep, hexValue?] <;> rfl⟩
    | 2, _, _, _, _, _ =>
      exact ⟨['0', '0'], _, by decide, by simp [strRun, strStep, hexValue?] <;> rfl⟩
    | 3, _, hb, _, _, q3 =>
      have k := q3 rfl
      exact ⟨['0'], _, by decide, by simp [strRun, strStep, hexValue?] <;> rfl⟩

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

private theorem top_result (st : State) (v : Value) : (deliver st v).frames = [] → (deliver st v).result.isSome := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => intro; rfl
  | cons f fs => cases f <;> intro h <;> cases h

private theorem numStep_zero {n : Num} (hc : canEnd n.phase = false) :
    ∃ n', numStep n '0' = .next n' ∧ canEnd n'.phase = true := by
  unfold numStep
  cases hp : n.phase <;> simp [hp, canEnd] at hc ⊢

@[simp] private theorem deliver_literal (b : Nat) (fs : List Frame) (r : Option Value) (w : Word) (k : Nat)
    (v : Value) :
    deliver ⟨b, fs, r, .literal w k⟩ v = deliver ⟨b, fs, r, .value⟩ v := by
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

private theorem run_literal_rest (b : Nat) (fs : List Frame) (r : Option Value) {w : Word} {k : Nat} (hk0 : 0 < k)
    (hk : k < w.chars.length) :
    run ⟨b, fs, r, .literal w k⟩ (w.chars.drop k) = some (deliver ⟨b, fs, r, .value⟩ w.value) := by
  match w, k, hk0, hk with
  | .null, 1, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value]
  | .null, 2, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value]
  | .null, 3, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value]
  | .null, k + 4, _, hk =>
    simp only [Word.chars, List.length_cons, List.length_nil] at hk
    omega
  | .true, 1, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value]
  | .true, 2, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value]
  | .true, 3, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value]
  | .true, k + 4, _, hk =>
    simp only [Word.chars, List.length_cons, List.length_nil] at hk
    omega
  | .false, 1, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value]
  | .false, 2, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value]
  | .false, 3, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value]
  | .false, 4, _, _ => simp [Word.chars, run_cons, step, stepLiteral, Word.value]
  | .false, k + 5, _, hk =>
    simp only [Word.chars, List.length_cons, List.length_nil] at hk
    omega

private theorem finish_via {st st₁ : State} {w : List Char} (hr : run st w = some st₁)
    (hf : ∃ w' v, (run st₁ w').bind finish = some v) : ∃ w v, (run st w).bind finish = some v := by
  obtain ⟨w', v, hw⟩ := hf
  exact ⟨w ++ w', v, by rw [run_append, hr]; simpa using hw⟩

private theorem finish_deliver (st : State) (v : Value) : ∃ w u, (run (deliver st v) w).bind finish = some u :=
  finish_of_after (flush_after (mode_deliver _ _)) (mode_deliver _ _) (top_result _ _)

private theorem run_key_fresh {b : Nat} {ms : List (String × Value)} {keys : Std.TreeSet String compare} {pk : String}
    {fs : List Frame}
    {r : Option Value} (hk : KeysOf keys (ms.map (·.1))) (held : List Char) :
    ∃ w st₁, run ⟨b, .table ms keys pk :: fs, r, .string true held .none⟩ w = some st₁ ∧
      ∃ w' v, (run st₁ w').bind finish = some v := by
  obtain ⟨n, hn⟩ := exists_fresh (ms.map (·.1)) held.reverse
  have hc : keys.contains (String.ofList (List.replicate n 'a' ++ held).reverse) = false := by
    cases h : keys.contains (String.ofList (List.replicate n 'a' ++ held).reverse) with
    | false => rfl
    | true =>
      have := (hk _).mp h
      rw [List.reverse_append, List.reverse_replicate] at this
      exact absurd this hn
  have h1 := run_strRun (b := b) (fs := .table ms keys pk :: fs) (r := r) (key := true)
    (ext := List.replicate n 'a') (fun c hc => by simp at hc; rw [hc.2]; decide) (strRun_plain n held)
  refine ⟨List.replicate n 'a' ++ ['"', ':'],
    ⟨b, .table ms (keys.insert (String.ofList (List.replicate n 'a' ++ held).reverse))
      (String.ofList (List.replicate n 'a' ++ held).reverse) :: fs, r, .value⟩, ?_,
    finish_via (run_word _ rfl .null) (finish_deliver _ _)⟩
  rw [run_append, h1]
  have hc' := hc
  simp at hc'
  have hmem : String.ofList held.reverse ++ String.ofList (List.replicate n 'a') ∉ keys := by
    intro h
    rw [Std.TreeSet.mem_iff_contains, hc'] at h
    cases h
  simp [run_cons, step, stepString, closeString, closeKey, hmem, stepColon, isWs]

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
  | colon =>
    have hr : run ⟨b, fs, r, .colon⟩ [':'] = some ⟨b, fs, r, .value⟩ := by simp [run_cons, step, stepColon, isWs]
    exact finish_via hr (finish_via (run_word _ rfl .null) (finish_deliver _ _))
  | key =>
    match fs, h with
    | .table ms keys pk :: fs', ⟨_, _, _, _, _, hk, _⟩ =>
      have hr : run ⟨b, .table ms keys pk :: fs', r, .key⟩ ['"'] =
          some ⟨b, .table ms keys pk :: fs', r, .string true [] .none⟩ := by
        simp [run_cons, step, stepKey, isWs]
      obtain ⟨w, st₁, h1, h2⟩ := run_key_fresh (b := b) (fs := fs') (r := r) (pk := pk) hk []
      exact finish_via hr (finish_via h1 h2)
  | literal w k =>
    obtain ⟨_, _, hk0, hk, _⟩ := h
    exact finish_via (run_literal_rest b fs r hk0 hk) (finish_deliver _ _)
  | number n =>
    cases hc : canEnd n.phase with
    | true =>
      have hf : flush ⟨b, fs, r, .number n⟩ = some (deliver ⟨b, fs, r, .number n⟩ (numValue n)) := by
        simp [flush, hc]
      exact finish_of_after hf (mode_deliver _ _) (top_result _ _)
    | false =>
      obtain ⟨n', hn', hc'⟩ := numStep_zero hc
      have hr : run ⟨b, fs, r, .number n⟩ ['0'] = some ⟨b, fs, r, .number n'⟩ := by
        simp [run_cons, step, stepNumber, hn']
      have hf : flush ⟨b, fs, r, .number n'⟩ = some (deliver ⟨b, fs, r, .number n'⟩ (numValue n')) := by
        simp [flush, hc']
      exact finish_via hr (finish_of_after hf (mode_deliver _ _) (top_result _ _))
  | string key held e =>
    cases key with
    | false =>
      obtain ⟨pre, tok, -, -, hp⟩ := h
      obtain ⟨ext, held', hq, hs⟩ := strPre_close hp
      have h1 := run_strRun (b := b) (fs := fs) (r := r) (key := false) hq hs
      have h2 : run ⟨b, fs, r, .string false held' .none⟩ ['"'] =
          some (deliver ⟨b, fs, r, .string false held' .none⟩ (.string (String.ofList held'.reverse))) := by
        simp [run_cons, step, stepString, closeString]
      exact finish_via h1 (finish_via h2 (finish_deliver _ _))
    | true =>
      match fs, h with
      | .table ms keys pk :: fs', ⟨_, _, tok, _, _, _, hk, _, hp⟩ =>
        obtain ⟨ext, held', hq, hs⟩ := strPre_close hp
        have h1 := run_strRun (b := b) (fs := .table ms keys pk :: fs') (r := r) (key := true) hq hs
        obtain ⟨w, st₁, h2, h3⟩ := run_key_fresh (b := b) (fs := fs') (r := r) (pk := pk) hk held'
        exact finish_via h1 (finish_via h2 h3)

private theorem inv_start (d : Nat) : Inv [] (start d) := ⟨rfl, ws_nil⟩

theorem finish_run (d : Nat) (cs : List Char) (v : Value) :
    ((run (start d) cs).bind finish) = some v ↔ Text cs v ∧ v.depth ≤ d := by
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

theorem alive_run (d : Nat) (cs : List Char) :
    (run (start d) cs).isSome ↔ ∃ rest v, Text (cs ++ rest) v ∧ v.depth ≤ d := by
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

end Scan

end ExactJSON
