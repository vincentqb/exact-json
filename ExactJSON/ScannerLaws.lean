module

public import ExactJSON.Scanner
public import ExactJSON.Spelled
public import ExactJSON.DecimalText
public import ExactJSON.Normalize
public import ExactJSON.Write

public section

namespace ExactJSON

namespace Scan

open Spelled
open Rfc8259 (Ws Digits Whole Fraction Exponent Chars hexValue? hex4? unescape? digitsValue numberOf)

@[simp] private theorem run_nil (st : State) : run st [] = some st := rfl

private theorem run_cons (st : State) (c : Char) (cs : List Char) : run st (c :: cs) = (step st c).bind (run · cs) := by
  simp [run, List.foldlM_cons]

private theorem run_append (st : State) (xs ys : List Char) : run st (xs ++ ys) = (run st xs).bind (run · ys) := by
  simp [run, List.foldlM_append]

@[simp] private theorem deliver_mode (st : State) (m : Mode) (v : Value) :
    deliver { st with mode := m } v = deliver st v := by
  rcases st with ⟨sp, b, fs, r, m'⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

@[simp] private theorem budget_deliver (st : State) (v : Value) : (deliver st v).budget = st.budget := by
  rcases st with ⟨sp, b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

@[simp] private theorem mode_deliver (st : State) (v : Value) : (deliver st v).mode = .after := by
  rcases st with ⟨sp, b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

@[simp] private theorem spelling_deliver (st : State) (v : Value) : (deliver st v).spelling = st.spelling := by
  rcases st with ⟨sp, b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

@[simp] private theorem length_deliver (st : State) (v : Value) : (deliver st v).frames.length = st.frames.length := by
  rcases st with ⟨sp, b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

private theorem gap_any {c : Char} : gap .any c = true ↔ c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r' := by
  simp [gap, or_assoc]

private theorem gap_ws {sp : Spelling} {c : Char} (h : gap sp c = true) : c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r' := by
  cases sp with
  | any => exact gap_any.mp h
  | canonical => simp [gap] at h

@[simp] private theorem gap_eq_false {sp : Spelling} {c : Char}
    (h : (c == ' ' || c == '\t' || c == '\n' || c == '\r') = false) : gap sp c = false := by
  cases sp <;> simp_all [gap]

private theorem gap_iff {sp : Spelling} {w : List Char} : Gap sp w ↔ ∀ c ∈ w, gap sp c = true := by
  cases sp with
  | any => simp only [Gap, Ws, gap_any]
  | canonical =>
    simp only [Gap, gap]
    constructor
    · rintro rfl
      simp
    · intro h
      cases w with
      | nil => rfl
      | cons c w => simpa using h c List.mem_cons_self

private theorem gap_nil {sp : Spelling} : Gap sp [] := gap_iff.mpr (by simp)

private theorem gap_append {sp : Spelling} {a b : List Char} (ha : Gap sp a) (hb : Gap sp b) : Gap sp (a ++ b) :=
  gap_iff.mpr fun c hc => (List.mem_append.mp hc).elim (gap_iff.mp ha c) (gap_iff.mp hb c)

private theorem gap_snoc {sp : Spelling} {a : List Char} (ha : Gap sp a) {c : Char} (hc : gap sp c = true) :
    Gap sp (a ++ [c]) :=
  gap_append ha (gap_iff.mpr (by simpa using hc))

private theorem gap_number {sp : Spelling} {c : Char} (h : gap sp c = true) : isNumberChar c = false := by
  rcases gap_ws h with rfl | rfl | rfl | rfl <;> rfl

private theorem step_gap {st : State} {c : Char} (hc : gap st.spelling c = true)
    (hm : st.mode = .value ∨ st.mode = .key ∨ st.mode = .colon ∨ st.mode = .after) : step st c = some st := by
  rcases hm with hm | hm | hm | hm <;> simp [step, hm, stepValue, stepKey, stepColon, stepAfter, hc]

private theorem run_gap {st : State} (hm : st.mode = .value ∨ st.mode = .key ∨ st.mode = .colon ∨ st.mode = .after) :
    ∀ {w : List Char}, Gap st.spelling w → run st w = some st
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

private theorem flush_sep {st₁ st₂ : State} (h : flush st₁ = some st₂) {a : List Char} (ha : Gap st₂.spelling a)
    {c : Char} (hc : isNumberChar c = false) (t : List Char) : run st₁ (a ++ c :: t) = run st₂ (a ++ c :: t) := by
  cases a with
  | nil => exact run_flush h hc
  | cons x a => exact run_flush h (gap_number ((gap_iff.mp ha) x List.mem_cons_self))

private theorem run_word (st : State) (hm : st.mode = .value) (w : Word) :
    run st w.chars = some (deliver st w.value) := by
  cases w <;> simp [Word.chars, run_cons, step, hm, stepValue, startValue, stepLiteral, Word.value]

private def KeyMem : Spelling → Std.TreeSet String compare → List String → Prop
  | .any, keys, ks => ∀ k, keys.contains k = true ↔ k ∈ ks
  | .canonical, _, _ => True

private def Keyed : Spelling → List String → Prop
  | .any, ks => ks.Nodup
  | .canonical, ks => ks.Pairwise (· < ·)

private def Fresh : Spelling → List (String × Value) → String → Prop
  | .any, ms, k => k ∉ ms.map (·.1)
  | .canonical, ms, k => ∀ m ∈ ms.head?, m.1 < k

private theorem keyMem_empty (sp : Spelling) : KeyMem sp {} [] := by
  cases sp with
  | any => intro k; simp
  | canonical => trivial

private theorem keyMem_insert {keys : Std.TreeSet String compare} {ks : List String}
    (h : KeyMem .any keys ks) (key : String) : KeyMem .any (keys.insert key) (key :: ks) := by
  intro k
  rw [Std.TreeSet.contains_insert, Bool.or_eq_true, h, List.mem_cons, beq_iff_eq, Std.compare_eq_iff_eq, eq_comm]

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

private theorem hex4_some {a b c d : Char} {u : Nat} (h : hex4? a b c d = some u) :
    ∃ ha hb hc hd, hexValue? a = some ha ∧ hexValue? b = some hb ∧ hexValue? c = some hc ∧ hexValue? d = some hd ∧
      u = ha * 4096 + hb * 256 + hc * 16 + hd := by
  unfold hex4? at h
  cases ha : hexValue? a <;> cases hb : hexValue? b <;> cases hc : hexValue? c <;> cases hd : hexValue? d <;>
    simp_all [bind, Option.bind, pure]

private theorem step_plain (st : State) (hsp : st.spelling = .any) (key : Bool) (acc : String) (o : Order)
    {c : Char} (h1 : 0x20 ≤ c.toNat) (h2 : c ≠ '"') (h3 : c ≠ '\\') :
    step { st with mode := .string key acc .none o } c = some { st with mode := .string key (acc.push c) .none o } := by
  simp [step, stepString, strStep, strChar, hsp, anyChar, h2, h3, Nat.not_lt.mpr h1]

private theorem run_escape (st : State) (hsp : st.spelling = .any) (key : Bool) (acc : String) (o : Order)
    {e c : Char} (he : unescape? e = some c) (t : List Char) :
    run { st with mode := .string key acc .none o } ('\\' :: e :: t) =
      run { st with mode := .string key (acc.push c) .none o } t := by
  have hu : e ≠ 'u' := by
    rintro rfl
    simp [unescape?] at he
  simp [run_cons, step, stepString, strStep, strChar, hsp, anyChar, hu, he]

private theorem run_unicode (st : State) (hsp : st.spelling = .any) (key : Bool) (acc : String) (o : Order)
    {a b c d : Char} {u : Nat} (hu : hex4? a b c d = some u) (hr : u < 0xD800 ∨ 0xE000 ≤ u) (t : List Char) :
    run { st with mode := .string key acc .none o } ('\\' :: 'u' :: a :: b :: c :: d :: t) =
      run { st with mode := .string key (acc.push (Char.ofNat u)) .none o } t := by
  obtain ⟨ha, hb, hc, hd, hha, hhb, hhc, hhd, rfl⟩ := hex4_some hu
  have la := hexValue_lt hha
  have lb := hexValue_lt hhb
  have lc := hexValue_lt hhc
  have ld := hexValue_lt hhd
  have h1 : ¬(0xDC ≤ ha * 16 + hb ∧ ha * 16 + hb ≤ 0xDF) := by omega
  have h3 : ((ha * 16 + hb) * 16 + hc) * 16 + hd = ha * 4096 + hb * 256 + hc * 16 + hd := by omega
  have h4 : ¬(0xD800 ≤ ha * 4096 + hb * 256 + hc * 16 + hd ∧ ha * 4096 + hb * 256 + hc * 16 + hd < 0xDC00) := by omega
  simp [run_cons, step, stepString, strStep, strChar, hsp, anyChar, hha, hhb, hhc, hhd, h1, h3, h4]

private theorem run_surrogates (st : State) (hsp : st.spelling = .any) (key : Bool) (acc : String) (o : Order)
    {a b c d e f g h : Char} {high low : Nat} (hh : hex4? a b c d = some high) (h1 : 0xD800 ≤ high)
    (h2 : high < 0xDC00) (hl : hex4? e f g h = some low) (h3 : 0xDC00 ≤ low) (h4 : low < 0xE000) (t : List Char) :
    run { st with mode := .string key acc .none o }
      ('\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: t) =
      run { st with mode := .string key (acc.push (pairChar high low)) .none o } t := by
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
  simp [run_cons, step, stepString, strStep, strChar, hsp, anyChar, e1, e2, e3, e4, f1, f2, f3, f4, k1, k4, pairChar, k5, k6,
    k7]

private theorem push_ofList (acc : String) (c : Char) (l : List Char) :
    acc.push c ++ String.ofList l = acc ++ String.ofList (c :: l) :=
  String.toList_inj.mp (by simp)

private theorem chars_run : ∀ {t held : List Char}, Chars t held → ∀ (st : State), st.spelling = .any →
    ∀ (key : Bool) (acc : String) (o : Order),
    run { st with mode := .string key acc .none o } t =
      some { st with mode := .string key (acc ++ String.ofList held) .none o }
  | _, _, .nil, st, _, key, acc, o => by simp [String.toList_inj.mp (show (acc ++ String.ofList []).toList = acc.toList by simp)]
  | _, _, .plain h1 h2 h3 ht, st, hsp, key, acc, o => by
    rw [run_cons, step_plain st hsp key acc o h1 h2 h3]
    simp only [Option.bind_some]
    rw [chars_run ht st hsp key, push_ofList]
  | _, _, .escape he ht, st, hsp, key, acc, o => by
    rw [run_escape st hsp key acc o he, chars_run ht st hsp key, push_ofList]
  | _, _, .unicode hu hr ht, st, hsp, key, acc, o => by
    rw [run_unicode st hsp key acc o hu hr, chars_run ht st hsp key, push_ofList]
  | _, _, .surrogates hh h1 h2 hl h3 h4 ht, st, hsp, key, acc, o => by
    rw [run_surrogates st hsp key acc o hh h1 h2 hl h3 h4, chars_run ht st hsp key, push_ofList]
    simp [pairChar]

private def escText (cs : List Char) : List Char := cs.flatMap fun c => (escapeChar c).toList

private theorem escText_nil : escText [] = [] := rfl

private theorem escText_append (xs ys : List Char) : escText (xs ++ ys) = escText xs ++ escText ys := by
  simp [escText, List.flatMap_append]

private theorem escText_cons (c : Char) (cs : List Char) : escText (c :: cs) = (escapeChar c).toList ++ escText cs := by
  simp [escText]

private theorem stringText_toList (s : String) : (stringText s).toList = '"' :: (escText s.toList ++ ['"']) := by
  simp [stringText, String.toList_append, String.toList_join, escText, List.flatMap_map]

private theorem raw_escape {c : Char} (h : raw c = true) : (escapeChar c).toList = [c] := by
  simp only [raw, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h8 : c ≠ '\x08' := fun e => by subst e; simp [mustEscape] at h3
  have h9 : c ≠ '\t' := fun e => by subst e; simp [mustEscape] at h3
  have h10 : c ≠ '\n' := fun e => by subst e; simp [mustEscape] at h3
  have h12 : c ≠ '\x0c' := fun e => by subst e; simp [mustEscape] at h3
  have h13 : c ≠ '\r' := fun e => by subst e; simp [mustEscape] at h3
  simp [escapeChar, h1, h2, h3, h8, h9, h10, h12, h13]

private theorem short_escape {x d : Char} (h : short? x = some d) : (escapeChar d).toList = ['\\', x] := by
  unfold short? at h
  split at h
  · cases h; rename_i e; subst e; decide
  · split at h
    · cases h; rename_i e; subst e; decide
    · split at h
      · cases h; rename_i e; subst e; decide
      · split at h
        · cases h; rename_i e; subst e; decide
        · split at h
          · cases h; rename_i e; subst e; decide
          · split at h
            · cases h; rename_i e; subst e; decide
            · split at h
              · cases h; rename_i e; subst e; decide
              · cases h

private theorem short_lt {x d : Char} (h : short? x = some d) : d.toNat ≤ 0x5C := by
  unfold short? at h
  repeat' (first | (split at h <;> try (cases h; decide)) | cases h)

private def hexDigits : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, code => hexDigits k (code / 16) ++ [hexChar (code % 16)]

private theorem uCode_lt {n : Nat} (h : uCode n = true) : n ≤ 0x2029 := by
  simp only [uCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

private theorem uCode_valid {n : Nat} (h : uCode n = true) : n.isValidChar := by
  have := uCode_lt h
  left
  omega

private theorem toNat_ofNat_valid {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  simp [Char.ofNat, h, Char.ofNatAux, Char.toNat]

private theorem uCode_mustEscape {n : Nat} (h : uCode n = true) : mustEscape (Char.ofNat n) = true := by
  have hv := toNat_ofNat_valid (uCode_valid h)
  simp only [uCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [mustEscape, hv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem uCode_escape {n : Nat} (h : uCode n = true) :
    (escapeChar (Char.ofNat n)).toList = '\\' :: 'u' :: hexDigits 4 n := by
  have hv := toNat_ofNat_valid (uCode_valid h)
  have hm := uCode_mustEscape h
  have hne : ∀ d : Char, d.toNat ≠ n → Char.ofNat n ≠ d := fun d hd e => hd (by rw [← e, hv])
  have hu := h
  simp only [uCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
  have e1 : Char.ofNat n ≠ '"' := hne _ (by simp; omega)
  have e2 : Char.ofNat n ≠ '\\' := hne _ (by simp; omega)
  have e3 : Char.ofNat n ≠ '\x08' := hne _ (by simp; omega)
  have e4 : Char.ofNat n ≠ '\t' := hne _ (by simp; omega)
  have e5 : Char.ofNat n ≠ '\n' := hne _ (by simp; omega)
  have e6 : Char.ofNat n ≠ '\x0c' := hne _ (by simp; omega)
  have e7 : Char.ofNat n ≠ '\r' := hne _ (by simp; omega)
  simp only [escapeChar, e1, e2, e3, e4, e5, e6, e7, hm, ite_false, ite_true, hv, String.toList_append]
  simp [hexDigits, Nat.div_div_eq_div_mul]

private theorem escape_cases (c : Char) :
    (raw c = true ∧ (escapeChar c).toList = [c]) ∨ (∃ x, short? x = some c ∧ (escapeChar c).toList = ['\\', x]) ∨
      (uCode c.toNat = true ∧ Char.ofNat c.toNat = c ∧ (escapeChar c).toList = '\\' :: 'u' :: hexDigits 4 c.toNat) := by
  by_cases h1 : c = '"'
  · subst h1; exact .inr (.inl ⟨'"', rfl, by decide⟩)
  by_cases h2 : c = '\\'
  · subst h2; exact .inr (.inl ⟨'\\', rfl, by decide⟩)
  by_cases h3 : c = '\x08'
  · subst h3; exact .inr (.inl ⟨'b', rfl, by decide⟩)
  by_cases h4 : c = '\t'
  · subst h4; exact .inr (.inl ⟨'t', rfl, by decide⟩)
  by_cases h5 : c = '\n'
  · subst h5; exact .inr (.inl ⟨'n', rfl, by decide⟩)
  by_cases h6 : c = '\x0c'
  · subst h6; exact .inr (.inl ⟨'f', rfl, by decide⟩)
  by_cases h7 : c = '\r'
  · subst h7; exact .inr (.inl ⟨'r', rfl, by decide⟩)
  have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  cases hm : mustEscape c
  · left
    refine ⟨by simp [raw, h1, h2, hm], ?_⟩
    simp [escapeChar, h1, h2, h3, h4, h5, h6, h7, hm]
  · right; right
    have hu : uCode c.toNat = true := by
      have ne : ∀ d : Char, c ≠ d → c.toNat ≠ d.toNat := fun d hd e => hd (Char.ext (UInt32.toNat_inj.mp e))
      have n3 := ne _ h3; have n4 := ne _ h4; have n5 := ne _ h5; have n6 := ne _ h6; have n7 := ne _ h7
      simp only [mustEscape, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      simp only [uCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      simp at n3 n4 n5 n6 n7
      omega
    refine ⟨hu, hc, ?_⟩
    have := uCode_escape hu
    rwa [hc] at this

private theorem floor_le {o o' : Order} {c : Char} (h : o.next c = some o') : floor o ≤ c.toNat := by
  cases o with
  | free => exact Nat.zero_le _
  | pre rest =>
    cases rest with
    | nil => exact Nat.zero_le _
    | cons d r =>
      simp only [Order.next] at h
      simp only [floor]
      split at h
      · rename_i hlt; exact Nat.le_of_lt hlt
      · split at h
        · rename_i he; subst he; exact Nat.le_refl _
        · cases h

private theorem lowerHex_hexChar {n : Nat} (h : n < 16) : lowerHex? (hexChar n) = some n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨
    n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem uAny_of {lo hi n : Nat} (h1 : lo ≤ n) (h2 : n ≤ hi) (h : uCode n = true) : uAny lo hi = true := by
  simp only [uCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [uAny, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem run_escapeChar (st : State) (hsp : st.spelling = .canonical) (key : Bool) (held : String)
    {o o' : Order} {c : Char} (h : o.next c = some o') :
    run { st with mode := .string key held .none o } (escapeChar c).toList =
      some { st with mode := .string key (held.push c) .none o' } := by
  have hf := floor_le h
  rcases escape_cases c with ⟨hr, he⟩ | ⟨x, hx, he⟩ | ⟨hu, hc, he⟩
  · rw [he]
    have h1 : c ≠ '"' := by intro e; subst e; simp [raw] at hr
    have h2 : c ≠ '\\' := by intro e; subst e; simp [raw] at hr
    simp [run_cons, step, stepString, strStep, strChar, hsp, canonicalChar, h1, h2, hr, h]
  · rw [he]
    have hl := short_lt hx
    have hxu : x ≠ 'u' := by intro e; subst e; simp [short?] at hx
    simp [run_cons, step, stepString, strStep, strChar, hsp, canonicalChar, hexUnit_eq, hxu, hx, h, show floor o ≤ 0x2029 by omega]
  · rw [he]
    have hlt := uCode_lt hu
    have d1 : c.toNat / 4096 < 16 := by omega
    have d2 : c.toNat / 256 % 16 < 16 := Nat.mod_lt _ (by decide)
    have d3 : c.toNat / 16 % 16 < 16 := Nat.mod_lt _ (by decide)
    have d4 : c.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    have e1 : 0 * 16 + c.toNat / 4096 = c.toNat / 4096 := by omega
    have e2 : c.toNat / 4096 * 16 + c.toNat / 256 % 16 = c.toNat / 256 := by omega
    have e3 : c.toNat / 256 * 16 + c.toNat / 16 % 16 = c.toNat / 16 := by omega
    have e4 : c.toNat / 16 * 16 + c.toNat % 16 = c.toNat := by omega
    have u1 : uAny (max (c.toNat / 4096 * 16 ^ (3 - 0)) (floor o)) ((c.toNat / 4096 + 1) * 16 ^ (3 - 0) - 1) = true :=
      uAny_of (n := c.toNat) (by simp; omega) (by simp; omega) hu
    have u2 : uAny (max (c.toNat / 256 * 16 ^ (3 - 1)) (floor o)) ((c.toNat / 256 + 1) * 16 ^ (3 - 1) - 1) = true :=
      uAny_of (n := c.toNat) (by simp; omega) (by simp; omega) hu
    have u3 : uAny (max (c.toNat / 16 * 16 ^ (3 - 2)) (floor o)) ((c.toNat / 16 + 1) * 16 ^ (3 - 2) - 1) = true :=
      uAny_of (n := c.toNat) (by simp; omega) (by simp; omega) hu
    simp only [hexDigits, Nat.div_div_eq_div_mul, List.nil_append, List.cons_append]
    rw [show 16 * 16 = 256 by rfl, show 256 * 16 = 4096 by rfl, Nat.mod_eq_of_lt d1]
    simp only [run_cons, step, stepString, strStep, strChar, hsp, canonicalChar, hexUnit_eq, show floor o ≤ 0x2029 by omega, ite_true,
      Option.bind_some, show ('\\' : Char) ≠ '"' by decide, lowerHex_hexChar d1, lowerHex_hexChar d2,
      lowerHex_hexChar d3, lowerHex_hexChar d4, ite_false, show (0 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 3 by decide,
      show (2 : Nat) ≠ 3 by decide, e1, e2, e3, e4, u1, u2, u3, hu, hc, h, Option.map_some, run_nil]

private def orun (o : Order) (cs : List Char) : Option Order := cs.foldlM Order.next o

private theorem orun_cons (o : Order) (c : Char) (cs : List Char) : orun o (c :: cs) = (o.next c).bind (orun · cs) := by
  simp [orun, List.foldlM_cons]

private theorem orun_snoc (o : Order) (xs : List Char) (c : Char) :
    orun o (xs ++ [c]) = (orun o xs).bind (·.next c) := by
  simp [orun, List.foldlM_append]

private theorem orun_free : ∀ cs : List Char, orun .free cs = some .free
  | [] => rfl
  | c :: cs => by rw [orun_cons]; exact orun_free cs

private theorem orun_prefix : ∀ (h r : List Char), orun (.pre (h ++ r)) h = some (.pre r)
  | [], r => rfl
  | c :: h, r => by
    rw [orun_cons]
    simp only [List.cons_append, Order.next, Char.lt_irrefl, ite_false, ite_true, Option.bind_some]
    exact orun_prefix h r

private theorem orun_lt : ∀ {p k : List Char}, p < k → orun (.pre p) k = some .free
  | [], c :: k, _ => by rw [orun_cons]; simp [Order.next, orun_free]
  | d :: p, c :: k, h => by
    rw [orun_cons]
    rcases List.cons_lt_cons_iff.mp h with hl | ⟨rfl, hl⟩
    · simp [Order.next, hl, orun_free]
    · simp only [Order.next, Char.lt_irrefl, ite_false, ite_true, Option.bind_some]
      exact orun_lt hl

private theorem orun_spec : ∀ {p l : List Char} {o : Order}, orun (.pre p) l = some o →
    (o = .free ∧ p < l) ∨ (∃ r, o = .pre r ∧ p = l ++ r)
  | p, [], o, h => by
    simp only [orun, List.foldlM_nil] at h
    cases h
    exact .inr ⟨p, rfl, rfl⟩
  | [], c :: l, o, h => by
    rw [orun_cons] at h
    simp only [Order.next, Option.bind_some, orun_free, Option.some.injEq] at h
    exact .inl ⟨h.symm, List.nil_lt_cons c l⟩
  | d :: p, c :: l, o, h => by
    rw [orun_cons] at h
    simp only [Order.next] at h
    split at h
    · rename_i hlt
      rw [Option.bind_some, orun_free, Option.some.injEq] at h
      exact .inl ⟨h.symm, List.cons_lt_cons_iff.mpr (.inl hlt)⟩
    · split at h
      · rename_i he
        subst he
        rw [Option.bind_some] at h
        rcases orun_spec h with ⟨rfl, hlt⟩ | ⟨r, rfl, rfl⟩
        · exact .inl ⟨rfl, List.cons_lt_cons_iff.mpr (.inr ⟨rfl, hlt⟩)⟩
        · exact .inr ⟨r, rfl, rfl⟩
      · cases h

private theorem append_ofList_nil (s : String) : s ++ String.ofList [] = s := String.toList_inj.mp (by simp)

private theorem run_escText (st : State) (hsp : st.spelling = .canonical) (key : Bool) :
    ∀ (cs : List Char) (held : String) {o o' : Order}, orun o cs = some o' →
      run { st with mode := .string key held .none o } (escText cs) =
        some { st with mode := .string key (held ++ String.ofList cs) .none o' }
  | [], held, o, o', h => by
    simp only [orun, List.foldlM_nil] at h
    cases h
    rw [append_ofList_nil]
    rfl
  | c :: cs, held, o, o', h => by
    rw [orun_cons] at h
    cases hn : o.next c with
    | none => rw [hn] at h; cases h
    | some o₁ =>
      rw [hn, Option.bind_some] at h
      rw [escText_cons, run_append, run_escapeChar st hsp key held hn, Option.bind_some]
      rw [show ({ st with mode := .string key (held.push c) .none o₁ } : State) =
        { { st with mode := .string key (held.push c) .none o₁ } with mode := .string key (held.push c) .none o₁ } from rfl,
        run_escText _ hsp key cs (held.push c) h, push_ofList]

private theorem keyOrder_lt {ms : List (String × Value)} {keys : Std.TreeSet String compare} {pk : String}
    {fs : List Frame} {k : String} (h : Fresh .canonical ms k) :
    orun (keyOrder .canonical (.table ms keys pk :: fs)) k.toList = some .free := by
  rw [keyOrder_eq]
  cases ms with
  | nil => exact orun_free _
  | cons m ms =>
    obtain ⟨p, x⟩ := m
    exact orun_lt (String.toList_lt_toList_iff.mpr (h (p, x) rfl))

private theorem quote_value {st : State} (hm : st.mode = .value) :
    step st '"' = some { st with mode := .string false "" .none .free } := by
  simp [step, hm, stepValue, startValue]

private theorem quote_key {st : State} (hm : st.mode = .key) :
    step st '"' = some { st with mode := .string true "" .none (keyOrder st.spelling st.frames) } := by
  simp [step, hm, stepKey]

private theorem str_run {st : State} {cs : List Char} {s : String} (h : Str st.spelling cs s) (hm : st.mode = .value) :
    run st cs = some (deliver st (.string s)) := by
  cases hsp : st.spelling with
  | any =>
    rw [hsp] at h
    obtain ⟨t, held, rfl, ht, rfl⟩ := h
    rw [List.cons_append, run_cons, quote_value hm, Option.bind_some, run_append, chars_run ht st hsp false "" .free]
    simp [run_cons, step, stepString, strStep, closeString]
  | canonical =>
    rw [hsp] at h
    have h' : cs = '"' :: (escText s.toList ++ ['"']) := by rw [h]; exact stringText_toList s
    subst h'
    rw [run_cons, quote_value hm, Option.bind_some, run_append,
      run_escText st hsp false s.toList "" (orun_free _)]
    simp [run_cons, step, stepString, strStep, closeString, String.ofList_toList]

private theorem key_run {st : State} {k : List Char} {key : String} (h : Str st.spelling k key)
    {ms : List (String × Value)} {keys : Std.TreeSet String compare} {pending : String} {fs : List Frame}
    (hm : st.mode = .key) (hf : st.frames = .table ms keys pending :: fs) (hk : Fresh st.spelling ms key)
    (hkeys : KeyMem st.spelling keys (ms.map (·.1))) :
    ∃ keys', run st k = some { st with frames := .table ms keys' key :: fs, mode := .colon } ∧
      KeyMem st.spelling keys' (key :: ms.map (·.1)) := by
  cases hsp : st.spelling with
  | any =>
    rw [hsp] at h hk hkeys
    obtain ⟨t, held, rfl, ht, rfl⟩ := h
    refine ⟨keys.insert (String.ofList held), ?_, keyMem_insert hkeys _⟩
    rw [List.cons_append, run_cons, quote_key hm, Option.bind_some, run_append,
      chars_run ht _ (by simp [hsp]) true "" _]
    have hk' : String.ofList held ∉ keys := by
      rw [Std.TreeSet.mem_iff_contains]
      intro hc
      exact hk ((hkeys _).mp hc)
    simp [run_cons, step, stepString, strStep, closeString, closeKey, hf, hsp, keyOrder_eq, addKey, hk', Order.closes]
  | canonical =>
    rw [hsp] at h hk
    refine ⟨keys, ?_, trivial⟩
    have h' : k = '"' :: (escText key.toList ++ ['"']) := by rw [h]; exact stringText_toList key
    subst h'
    have ho : orun (keyOrder st.spelling st.frames) key.toList = some .free := by
      rw [hsp, hf]
      exact keyOrder_lt hk
    rw [run_cons, quote_key hm, Option.bind_some, run_append, run_escText st hsp true key.toList "" ho]
    simp [run_cons, step, stepString, strStep, closeString, closeKey, hf, hsp, addKey, Order.closes, String.ofList_toList]

private theorem not_number {c : Char} (h : isNumberChar c = false) :
    c.isDigit = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E' ∧ c ≠ '+' ∧ c ≠ '-' := by
  simp only [isNumberChar, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem number_of_step {n n' : Numeral} {c : Char} (h : n.step c = some n') : isNumberChar c = true := by
  cases hc : isNumberChar c with
  | true => rfl
  | false =>
    obtain ⟨hd, hp, he, hE, hplus, hminus⟩ := not_number hc
    have h0 : c ≠ '0' := fun e => by subst e; exact absurd hd (by decide)
    have hx : isExp c = false := by simp [isExp, he, hE]
    exfalso
    cases n with
    | any n => cases hph : n.phase <;> simp [Numeral.step, Num.step, hph, hd, hp, hx, hplus, hminus, h0] at h
    | canonical n => cases hph : n.phase <;> simp [Numeral.step, Figure.step, hph, hd, hp, he, hminus, h0] at h

private theorem step_number {st : State} {n n' : Numeral} {c : Char} (hm : st.mode = .number n)
    (h : n.step c = some n') : step st c = some { st with mode := .number n' } := by
  simp [step, hm, stepNumber, number_of_step h, h]

private theorem digit_ne {c d : Char} (hc : c.isDigit = true) (hd : d.isDigit = false) : c ≠ d := by
  rintro rfl
  rw [hc] at hd
  cases hd

private theorem run_whole_digits (st : State) (n : Num) (hn : n.phase = .whole) :
    ∀ {ds : List Char}, (∀ c ∈ ds, c.isDigit = true) →
      run { st with mode := .number (.any n) } ds =
        some { st with mode := .number (.any { n with whole := ds.reverse ++ n.whole }) }
  | [], _ => by simp
  | c :: ds, h => by
    have hc := h c List.mem_cons_self
    rw [run_cons, step_number (n' := .any { n with whole := c :: n.whole }) rfl
      (by simp [Numeral.step, Num.step, hn, hc])]
    simp only [Option.bind_some]
    rw [run_whole_digits st { n with whole := c :: n.whole } hn (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

private theorem run_fraction_digits (st : State) (n : Num) (hn : n.phase = .fraction) :
    ∀ {ds : List Char}, (∀ c ∈ ds, c.isDigit = true) →
      run { st with mode := .number (.any n) } ds =
        some { st with mode := .number (.any { n with fraction := n.fraction.map (ds.reverse ++ ·) }) }
  | [], _ => by simp
  | c :: ds, h => by
    have hc := h c List.mem_cons_self
    rw [run_cons, step_number (n' := .any { n with fraction := n.fraction.map (c :: ·) }) rfl
      (by simp [Numeral.step, Num.step, hn, hc])]
    simp only [Option.bind_some]
    rw [run_fraction_digits st { n with fraction := n.fraction.map (c :: ·) } hn
        (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [Option.map_map, Function.comp_def]

private theorem run_power_digits (st : State) (n : Num) (hn : n.phase = .power) :
    ∀ {ds : List Char}, (∀ c ∈ ds, c.isDigit = true) →
      run { st with mode := .number (.any n) } ds =
        some { st with mode := .number (.any { n with power := n.power.map (ds.reverse ++ ·) }) }
  | [], _ => by simp
  | c :: ds, h => by
    have hc := h c List.mem_cons_self
    rw [run_cons, step_number (n' := .any { n with power := n.power.map (c :: ·) }) rfl
      (by simp [Numeral.step, Num.step, hn, hc])]
    simp only [Option.bind_some]
    rw [run_power_digits st { n with power := n.power.map (c :: ·) } hn (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [Option.map_map, Function.comp_def]

private theorem run_whole (st : State) (hsp : st.spelling = .any) (hm : st.mode = .value) (negative : Bool)
    {w : List Char} (hw : Whole w) :
    ∃ p, (p = .zero ∨ p = .whole) ∧ run st ((if negative then ['-'] else []) ++ w) =
      some { st with mode := .number (.any ⟨negative, w.reverse, none, false, none, p⟩) } := by
  obtain ⟨⟨hne, hdig⟩, hz⟩ := hw
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd := hdig d List.mem_cons_self
  have hds : ∀ c ∈ ds, c.isDigit = true := fun c hc => hdig c (List.mem_cons_of_mem _ hc)
  by_cases h0 : d = '0'
  · subst h0
    have : ds = [] := by simpa using hz rfl
    subst this
    refine ⟨.zero, Or.inl rfl, ?_⟩
    cases negative <;> simp [run_cons, step, hm, stepValue, startValue, numStart, hsp, stepNumber, Numeral.step,
      Num.step, isNumberChar]
  · refine ⟨.whole, Or.inr rfl, ?_⟩
    have hn : ∀ x : Char, x.isDigit = false → d ≠ x := fun x hx => digit_ne hd hx
    have s1 : step st d = some { st with mode := .number (.any ⟨false, [d], none, false, none, .whole⟩) } := by
      simp [step, hm, stepValue, startValue, numStart, hsp, hn ' ' (by decide), hn ']' (by decide), hn 'n' (by decide),
        hn 't' (by decide), hn 'f' (by decide), hn '"' (by decide), hn '[' (by decide), hn '{' (by decide),
        hn '-' (by decide), h0, hd, hn '\t' (by decide), hn '\n' (by decide), hn '\r' (by decide)]
    cases negative
    · simp only [Bool.false_eq_true, ite_false, List.nil_append]
      rw [run_cons, s1]
      simp only [Option.bind_some]
      rw [run_whole_digits st _ rfl hds]
      simp
    · simp only [ite_true, List.cons_append, List.nil_append]
      have s0 : step st '-' = some { st with mode := .number (.any ⟨true, [], none, false, none, .minus⟩) } := by
        simp [step, hm, stepValue, startValue, numStart, hsp]
      rw [run_cons, s0]
      simp only [Option.bind_some]
      rw [run_cons, step_number (n' := .any ⟨true, [d], none, false, none, .whole⟩) rfl
        (by simp [Numeral.step, Num.step, h0, hd])]
      simp only [Option.bind_some]
      rw [run_whole_digits st _ rfl hds]
      simp

private theorem run_fraction (st : State) {negative : Bool} {wr : List Char} {p : Phase} (hp : p = .zero ∨ p = .whole)
    {f : List Char} {fr : Option (List Char)} (hf : Fraction f fr) :
    run { st with mode := .number (.any ⟨negative, wr, none, false, none, p⟩) } f =
      some { st with mode := .number (.any ⟨negative, wr, fr.map List.reverse, false, none,
        if fr.isSome then .fraction else p⟩) } := by
  cases hf with
  | none => simp
  | some hds =>
    rename_i ds
    obtain ⟨hne, hdig⟩ := hds
    obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hd := hdig d List.mem_cons_self
    have hds' : ∀ c ∈ ds', c.isDigit = true := fun c hc => hdig c (List.mem_cons_of_mem _ hc)
    rw [run_cons, step_number (n' := .any ⟨negative, wr, some [], false, none, .point⟩) rfl
      (by rcases hp with rfl | rfl <;> simp [Numeral.step, Num.step])]
    simp only [Option.bind_some]
    rw [run_cons, step_number (n' := .any ⟨negative, wr, some [d], false, none, .fraction⟩) rfl
      (by simp [Numeral.step, Num.step, hd])]
    simp only [Option.bind_some]
    rw [run_fraction_digits st _ rfl hds']
    simp

private theorem exp_step {negative : Bool} {wr : List Char} {fro : Option (List Char)} {p : Phase}
    (hp : p = .zero ∨ p = .whole ∨ p = .fraction) {e : Char} (he : e = 'e' ∨ e = 'E') :
    (Numeral.any ⟨negative, wr, fro, false, none, p⟩).step e =
      some (.any ⟨negative, wr, fro, false, some [], .exponent⟩) := by
  rcases he with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> simp [Numeral.step, Num.step, isExp]

private theorem run_power (st : State) {negative : Bool} {wr : List Char} {fro : Option (List Char)} (minus : Bool)
    {ds : List Char} (hds : Digits ds) :
    run { st with mode := .number (.any ⟨negative, wr, fro, minus, some [], .sign⟩) } ds =
      some { st with mode := .number (.any ⟨negative, wr, fro, minus, some ds.reverse, .power⟩) } := by
  obtain ⟨hne, hdig⟩ := hds
  obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd := hdig d List.mem_cons_self
  have hds' : ∀ c ∈ ds', c.isDigit = true := fun c hc => hdig c (List.mem_cons_of_mem _ hc)
  rw [run_cons, step_number (n' := .any ⟨negative, wr, fro, minus, some [d], .power⟩) rfl
    (by simp [Numeral.step, Num.step, hd])]
  simp only [Option.bind_some]
  rw [run_power_digits st _ rfl hds']
  simp

private theorem run_exponent (st : State) {negative : Bool} {wr : List Char} {fro : Option (List Char)} {p : Phase}
    (hp : p = .zero ∨ p = .whole ∨ p = .fraction) {e : List Char} {ex : Option Int} (he : Exponent e ex) :
    ∃ minus pw p', canEnd p' = true ∧
      pw.map (fun ds => if minus then -(digitsValue ds.reverse : Int) else (digitsValue ds.reverse : Int)) = ex ∧
      run { st with mode := .number (.any ⟨negative, wr, fro, false, none, p⟩) } e =
        some { st with mode := .number (.any ⟨negative, wr, fro, minus, pw, p'⟩) } := by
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
    rw [run_cons, step_number (n' := .any ⟨negative, wr, fro, false, some [d], .power⟩) rfl
      (by simp [Numeral.step, Num.step, hd, digit_ne hd (d := '+') (by decide), digit_ne hd (d := '-') (by decide)])]
    simp only [Option.bind_some]
    rw [run_power_digits st _ rfl hds']
    simp
  | plus hE hds =>
    rename_i e ds
    refine ⟨false, some ds.reverse, .power, rfl, by simp, ?_⟩
    rw [run_cons, step_number rfl (exp_step hp hE)]
    simp only [Option.bind_some]
    rw [run_cons, step_number (n' := .any ⟨negative, wr, fro, false, some [], .sign⟩) rfl
      (by simp [Numeral.step, Num.step])]
    simp only [Option.bind_some]
    exact run_power st false hds
  | minus hE hds =>
    rename_i e ds
    refine ⟨true, some ds.reverse, .power, rfl, by simp, ?_⟩
    rw [run_cons, step_number rfl (exp_step hp hE)]
    simp only [Option.bind_some]
    rw [run_cons, step_number (n' := .any ⟨negative, wr, fro, true, some [], .sign⟩) rfl
      (by simp [Numeral.step, Num.step])]
    simp only [Option.bind_some]
    exact run_power st true hds

private theorem any_num_run {cs : List Char} {v : Value} (h : Rfc8259.Number cs v) (st : State)
    (hsp : st.spelling = .any) (hm : st.mode = .value) :
    ∃ st₁, run st cs = some st₁ ∧ flush st₁ = some (deliver st v) := by
  obtain ⟨negative, w, f, e, fr, ex, rfl, hw, hf, he, rfl⟩ := h
  obtain ⟨p, hp, h1⟩ := run_whole st hsp hm negative hw
  have hp2 : (if fr.isSome then Phase.fraction else p) = .zero ∨ (if fr.isSome then Phase.fraction else p) = .whole ∨
      (if fr.isSome then Phase.fraction else p) = .fraction := by
    split
    · exact Or.inr (Or.inr rfl)
    · rcases hp with h | h <;> simp [h]
  obtain ⟨minus, pw, p', hc, hpw, h3⟩ := run_exponent st (negative := negative) (wr := w.reverse)
    (fro := fr.map List.reverse) hp2 he
  refine ⟨{ st with mode := .number (.any ⟨negative, w.reverse, fr.map List.reverse, minus, pw, p'⟩) }, ?_, ?_⟩
  · rw [run_append, run_append, h1]
    simp only [Option.bind_some]
    rw [run_fraction st hp hf]
    simp only [Option.bind_some]
    exact h3
  · simp only [flush, Numeral.value?, hc, ite_true, Option.map_some, deliver_mode]
    congr 2
    simp only [Num.value, List.reverse_reverse, Option.map_map, Function.comp_def, hpw]
    simp

private def Lead (P : List Char) : Prop := P ≠ [] ∧ (∀ c ∈ P, c.isDigit = true) ∧ P.head? ≠ some '0'

private theorem digit_bounds {c : Char} (h : c.isDigit = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  have := Char.isDigit_iff_toNat.mp h
  simpa using this

private theorem digit_char {c : Char} (h : c.isDigit = true) : (c.toNat - 48).digitChar = c := by
  have hb := digit_bounds h
  apply Char.ext
  apply UInt32.toNat_inj.mp
  show (c.toNat - 48).digitChar.toNat = c.toNat
  rw [Nat.toNat_digitChar_of_lt_ten (by omega)]
  omega

private theorem toDigits_ofDigitChars : ∀ (cs : List Char) (init : Nat), 0 < init → (∀ c ∈ cs, c.isDigit = true) →
    Nat.toDigits 10 (Nat.ofDigitChars 10 cs init) = Nat.toDigits 10 init ++ cs
  | [], init, _, _ => by simp
  | c :: cs, init, hi, hd => by
    have hc := hd c List.mem_cons_self
    have hb := digit_bounds hc
    rw [Nat.ofDigitChars_cons, toDigits_ofDigitChars cs _ (by omega) (fun x hx => hd x (List.mem_cons_of_mem _ hx)),
      ← Nat.toDigits_append_toDigits (by decide) hi (show c.toNat - '0'.toNat < 10 by simp; omega),
      Nat.toDigits_of_lt_base (show c.toNat - '0'.toNat < 10 by simp; omega)]
    simp [digit_char hc]

private theorem toDigits_digitsValue {P : List Char} (h : Lead P) : Nat.toDigits 10 (Rfc8259.digitsValue P) = P := by
  obtain ⟨hne, hd, h0⟩ := h
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := hd c List.mem_cons_self
  have hb := digit_bounds hc
  have hc0 : c ≠ '0' := fun e => h0 (by simp [e])
  have hpos : 0 < c.toNat - 48 := by
    rcases Nat.eq_or_lt_of_le hb.1 with e | e
    · exact absurd (Char.ext (UInt32.toNat_inj.mp (show c.toNat = '0'.toNat by simp; omega))) hc0
    · omega
  simp only [Rfc8259.digitsValue_eq]
  rw [Nat.ofDigitChars_cons,
    toDigits_ofDigitChars cs _ (by simpa using hpos) (fun x hx => hd x (List.mem_cons_of_mem _ hx)),
    Nat.toDigits_of_lt_base (show 10 * 0 + (c.toNat - '0'.toNat) < 10 by simp; omega)]
  simp [digit_char hc]

private theorem digitsValue_pos {P : List Char} (h : Lead P) : 0 < Rfc8259.digitsValue P := by
  rcases Nat.eq_zero_or_pos (Rfc8259.digitsValue P) with e | e
  · have := toDigits_digitsValue h
    rw [e] at this
    exact absurd (by rw [← this, Nat.toDigits_zero]; rfl) h.2.2
  · exact e

private theorem digitsValue_snoc (P : List Char) (c : Char) :
    Rfc8259.digitsValue (P ++ [c]) = Rfc8259.digitsValue P * 10 + (c.toNat - 48) := by
  rw [digitsValue_append, Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]
  simp [Nat.mul_comm]

private theorem digitsValue_mod {P : List Char} {c : Char} (hc : c.isDigit = true) :
    Rfc8259.digitsValue (P ++ [c]) % 10 = c.toNat - 48 := by
  rw [digitsValue_snoc]
  have := digit_bounds hc
  omega

private theorem exists_snoc {P : List Char} (h : P ≠ []) : ∃ Q c, P = Q ++ [c] :=
  ⟨P.dropLast, P.getLast h, (List.dropLast_concat_getLast h).symm⟩

private theorem normal_of_last {P : List Char} (hP : Lead P) (hl : P.getLast? ≠ some '0') (q : Int) :
    Decimal.Normal (Rfc8259.digitsValue P) q := by
  apply Decimal.normal_of_mod
  obtain ⟨hne, hd, -⟩ := hP
  obtain ⟨Q, c, rfl⟩ := exists_snoc hne
  rw [digitsValue_mod (hd c (by simp))]
  have hb := digit_bounds (hd c (by simp))
  intro e
  apply hl
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  congr 1
  exact Char.ext (UInt32.toNat_inj.mp (show c.toNat = '0'.toNat by simp; omega))

private def body (ds : List Char) (q : Int) : List Char :=
  let n := ds.length
  let sci : Int := q + n - 1
  if -4 ≤ sci ∧ sci < 16 then
    if sci ≥ n - 1 then ds ++ Decimal.zeros (sci - (n - 1) : Int).toNat ++ ['.', '0']
    else if 0 ≤ sci then ds.take (sci.toNat + 1) ++ ['.'] ++ ds.drop (sci.toNat + 1)
    else ['0', '.'] ++ Decimal.zeros ((-sci).toNat - 1) ++ ds
  else
    ds.take 1 ++ ['.'] ++ (if n = 1 then ['0'] else ds.drop 1) ++ ['e'] ++ (toString sci).toList

private def sign (neg : Bool) : List Char := if neg then ['-'] else []

private theorem text_lead {neg : Bool} {J : List Char} (hJ : Lead J) {q : Int}
    (h : Decimal.Normal (Rfc8259.digitsValue J) q) :
    (write (.decimal ⟨neg, Rfc8259.digitsValue J, q, h⟩)).toList = sign neg ++ body J q := by
  have hpos := digitsValue_pos hJ
  simp only [write, Decimal.text, Nat.pos_iff_ne_zero.mp hpos, ite_false, String.toList_ofList, sign, body]
  rw [toDigits_digitsValue hJ]

private theorem write_zero (neg : Bool) :
    (write (.decimal ⟨neg, 0, 0, by decide⟩)).toList = sign neg ++ ['0', '.', '0'] := by
  cases neg <;> rfl

private theorem lead_append {P F : List Char} (hP : Lead P) (hF : ∀ c ∈ F, c.isDigit = true) : Lead (P ++ F) := by
  obtain ⟨hne, hd, h0⟩ := hP
  refine ⟨by simp [hne], fun c hc => ?_, ?_⟩
  · rcases List.mem_append.mp hc with h | h
    · exact hd c h
    · exact hF c h
  · obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
    simpa using h0

private theorem strip_lead : ∀ (k : Nat) (P : List Char), P.length = k → Lead P →
    ∃ J z, P = J ++ Decimal.zeros z ∧ Lead J ∧ J.getLast? ≠ some '0'
  | k, P, hk, hP => by
    obtain ⟨Q, c, rfl⟩ := exists_snoc hP.1
    by_cases hc : c = '0'
    · subst hc
      cases Q with
      | nil => exact absurd (by rfl) hP.2.2
      | cons a Q =>
        have hQ : Lead (a :: Q) :=
          ⟨by simp, fun x hx => hP.2.1 x (List.mem_append_left _ hx), by simpa using hP.2.2⟩
        obtain ⟨J, z, hJ, hlead, hl⟩ := strip_lead (k - 1) (a :: Q) (by simp at hk ⊢; omega) hQ
        refine ⟨J, z + 1, ?_, hlead, hl⟩
        rw [hJ]
        simp [Decimal.zeros, List.replicate_succ']
    · exact ⟨Q ++ [c], 0, by simp [Decimal.zeros], hP, by simpa using hc⟩
  termination_by k => k
  decreasing_by all_goals (simp at hk; omega)

private theorem text_point (neg : Bool) {P : List Char} (hP : Lead P) (hlen : P.length ≤ 16) :
    ∃ v, (write v).toList = sign neg ++ P ++ ['.', '0'] ∧ ∃ d, v = .decimal d := by
  obtain ⟨J, z, rfl, hJ, hl⟩ := strip_lead _ P rfl hP
  refine ⟨.decimal ⟨neg, Rfc8259.digitsValue J, z, normal_of_last hJ hl z⟩, ?_, _, rfl⟩
  rw [text_lead hJ]
  have hn : 1 ≤ J.length := List.length_pos_iff.mpr hJ.1
  simp only [Decimal.zeros, List.length_append, List.length_replicate] at hlen
  simp only [body, List.append_assoc]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  congr 2
  simp only [Decimal.zeros]
  congr 2
  omega

private theorem text_frac (neg : Bool) {P F : List Char} (hP : Lead P) (hlen : P.length ≤ 16) (hF : F ≠ [])
    (hFd : ∀ c ∈ F, c.isDigit = true) (hl : F.getLast? ≠ some '0') :
    ∃ v, (write v).toList = sign neg ++ P ++ '.' :: F ∧ ∃ d, v = .decimal d := by
  have hJ := lead_append hP hFd
  have hl' : (P ++ F).getLast? ≠ some '0' := by
    obtain ⟨Q, c, rfl⟩ := exists_snoc hF
    simpa [← List.append_assoc] using hl
  refine ⟨.decimal ⟨neg, Rfc8259.digitsValue (P ++ F), -(F.length : Int), normal_of_last hJ hl' _⟩, ?_, _, rfl⟩
  rw [text_lead hJ]
  have hn : 1 ≤ P.length := List.length_pos_iff.mpr hP.1
  have hf : 1 ≤ F.length := List.length_pos_iff.mpr hF
  simp only [body, List.length_append]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have e : (-(F.length : Int) + ((P.length + F.length : Nat) : Int) - 1).toNat + 1 = P.length := by omega
  rw [e, List.take_left' rfl, List.drop_left' rfl]
  simp

private theorem text_small (neg : Bool) {k : Nat} (hk : k ≤ 3) {D : List Char} (hD : Lead D)
    (hl : D.getLast? ≠ some '0') :
    ∃ v, (write v).toList = sign neg ++ ['0', '.'] ++ Decimal.zeros k ++ D ∧ ∃ d, v = .decimal d := by
  refine ⟨.decimal ⟨neg, Rfc8259.digitsValue D, -((k + D.length : Nat) : Int), normal_of_last hD hl _⟩, ?_, _, rfl⟩
  rw [text_lead hD]
  have hn : 1 ≤ D.length := List.length_pos_iff.mpr hD.1
  simp only [body]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have e : (-(-((k + D.length : Nat) : Int) + (D.length : Int) - 1)).toNat - 1 = k := by omega
  rw [e]
  simp

private theorem body_sci {ds : List Char} {q : Int} (h : ¬(-4 ≤ q + ds.length - 1 ∧ q + ds.length - 1 < 16)) :
    body ds q = ds.take 1 ++ ['.'] ++ (if ds.length = 1 then ['0'] else ds.drop 1) ++ ['e'] ++
      (toString (q + ds.length - 1)).toList := by
  simp only [body]
  rw [ite_eq_right h]

private theorem text_sci (neg : Bool) {c : Char} (hc : c.isDigit = true) (hc0 : c ≠ '0') {M : List Char}
    (hM : M = ['0'] ∨ (M ≠ [] ∧ (∀ x ∈ M, x.isDigit = true) ∧ M.getLast? ≠ some '0')) {e : Int} (he : 16 ≤ e ∨ e ≤ -5) :
    ∃ v, (write v).toList = sign neg ++ c :: '.' :: M ++ 'e' :: (toString e).toList ∧ ∃ d, v = .decimal d := by
  have hc1 : Lead [c] := ⟨by simp, by simp [hc], by simpa using hc0⟩
  rcases hM with rfl | ⟨hne, hd, hl⟩
  · refine ⟨.decimal ⟨neg, Rfc8259.digitsValue [c], e, normal_of_last hc1 (by simpa using hc0) _⟩, ?_, _, rfl⟩
    rw [text_lead hc1, body_sci (by simp; omega), show e + (([c] : List Char).length : Int) - 1 = e by simp]
    simp
  · have hJ : Lead (c :: M) :=
      ⟨by simp, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hc) (hd x), by simpa using hc0⟩
    have hl' : (c :: M).getLast? ≠ some '0' := by
      obtain ⟨Q, x, rfl⟩ := exists_snoc hne
      have e1 : (c :: (Q ++ [x])).getLast? = some x := by
        rw [show c :: (Q ++ [x]) = (c :: Q) ++ [x] from rfl, List.getLast?_concat]
      rw [e1]
      rwa [List.getLast?_concat] at hl
    have hlen := List.length_pos_iff.mpr hne
    refine ⟨.decimal ⟨neg, Rfc8259.digitsValue (c :: M), e - (M.length : Int), normal_of_last hJ hl' _⟩, ?_, _, rfl⟩
    rw [text_lead hJ, body_sci (by simp; omega),
      show e - (M.length : Int) + ((c :: M).length : Int) - 1 = e by simp; omega,
      ite_eq_right (show ¬(c :: M).length = 1 by simp; omega)]
    simp

private theorem write_int (neg : Bool) {P : List Char} (hP : Lead P) :
    (write (.integer (if neg then -(Rfc8259.digitsValue P : Int) else Rfc8259.digitsValue P))).toList =
      sign neg ++ P := by
  have hpos := digitsValue_pos hP
  simp only [write]
  rw [intToString_toList]
  cases neg
  · simp only [Bool.false_eq_true, ite_false, Int.natAbs_natCast, sign]
    rw [ite_eq_left (by omega), toDigits_digitsValue hP]
  · simp only [ite_true, sign, Int.natAbs_neg, Int.natAbs_natCast]
    rw [ite_eq_right (by omega), toDigits_digitsValue hP]

private theorem value_of_write {n : Figure} {v : Value} (hw : (write v).toList = n.token.reverse)
    (hv : (∃ z, v = .integer z) ∨ (∃ d, v = .decimal d)) : Figure.value? n = some v := by
  have hn : Rfc8259.numberValue (write v).toList = .ok v := by
    rcases hv with ⟨z, rfl⟩ | ⟨d, rfl⟩
    · exact numberValue_toString z
    · exact numberValue_text d
  rw [Figure.value?_eq]
  rw [← hw, hn]
  simp [Value.render_eq_write]

private def nrun (n : Figure) : List Char → Option Figure
  | [] => some n
  | c :: cs =>
    match n.step c with
    | some n' => nrun n' cs
    | none => none

private theorem nrun_append (n : Figure) : ∀ (xs ys : List Char), nrun n (xs ++ ys) = (nrun n xs).bind (nrun · ys)
  | [], ys => rfl
  | c :: xs, ys => by
    simp only [List.cons_append, nrun]
    cases n.step c with
    | some n' => exact nrun_append n' xs ys
    | none => rfl

private theorem nrun_whole : ∀ (ds : List Char) (n : Figure), n.phase = .whole → (∀ c ∈ ds, c.isDigit = true) →
    nrun n ds = some { n with token := ds.reverse ++ n.token, whole := n.whole + ds.length }
  | [], n, _, _ => by simp [nrun]
  | c :: ds, n, hp, hd => by
    have hc := hd c List.mem_cons_self
    simp only [nrun, Figure.step, hp, hc, ite_true]
    rw [nrun_whole ds _ rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, Option.some.injEq]
    congr 1
    omega

private theorem nrun_power : ∀ (ds : List Char) (n : Figure), n.phase = .power → (∀ c ∈ ds, c.isDigit = true) →
    nrun n ds = some { n with token := ds.reverse ++ n.token }
  | [], n, _, _ => by simp [nrun]
  | c :: ds, n, hp, hd => by
    have hc := hd c List.mem_cons_self
    simp only [nrun, Figure.step, hp, hc, ite_true]
    rw [nrun_power ds _ rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    simp

private def lastZeroOf (z : Bool) (ds : List Char) : Bool := (ds.getLast?.map fun x => decide (x = '0')).getD z

private def fracNum (n : Figure) (ds : List Char) : Figure :=
  { n with token := ds.reverse ++ n.token, frac := n.frac + ds.length, lastZero := lastZeroOf n.lastZero ds }

private theorem nrun_fraction : ∀ (ds : List Char) (n : Figure), n.phase = .fraction → (∀ c ∈ ds, c.isDigit = true) →
    nrun n ds = some (fracNum n ds)
  | [], n, _, _ => by simp [nrun, fracNum, lastZeroOf]
  | c :: ds, n, hp, hd => by
    have hc := hd c List.mem_cons_self
    simp only [nrun, Figure.step, hp, hc, ite_true]
    rw [nrun_fraction ds _ rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    cases ds <;> simp [fracNum, lastZeroOf, List.getLast?_cons, hp] <;> omega

private theorem nrun_small : ∀ (ds : List Char) (n : Figure), n.phase = .small → (∀ c ∈ ds, c.isDigit = true) →
    nrun n ds = some { n with token := ds.reverse ++ n.token, lastZero := lastZeroOf n.lastZero ds }
  | [], n, _, _ => by simp [nrun, lastZeroOf]
  | c :: ds, n, hp, hd => by
    have hc := hd c List.mem_cons_self
    simp only [nrun, Figure.step, hp, hc, ite_true]
    rw [nrun_small ds _ rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    cases ds <;> simp [lastZeroOf, List.getLast?_cons]

private theorem run_nrun (st : State) : ∀ (n : Figure) (cs : List Char) {n' : Figure}, nrun n cs = some n' →
    run { st with mode := .number (.canonical n) } cs = some { st with mode := .number (.canonical n') }
  | n, [], n', h => by cases h; rfl
  | n, c :: cs, n', h => by
    simp only [nrun] at h
    cases e : n.step c with
    | none => rw [e] at h; cases h
    | some n₁ =>
      rw [e] at h
      rw [run_cons, step_number (n' := .canonical n₁) rfl (by simp [Numeral.step, e]), Option.bind_some]
      exact run_nrun st n₁ cs h

private def figStart (c : Char) : Option Figure :=
  if c = '-' then some ⟨['-'], .minus, 0, 0, 0, false⟩
  else if c = '0' then some ⟨['0'], .zero, 1, 0, 0, true⟩
  else if c.isDigit then some ⟨[c], .whole, 1, 0, 0, false⟩
  else none

private def tokRun : List Char → Option Figure
  | [] => none
  | c :: cs => (figStart c).bind (nrun · cs)

private theorem figStart_cases {c : Char} {n : Figure} (h : figStart c = some n) :
    (c = '-' ∧ n = ⟨['-'], .minus, 0, 0, 0, false⟩) ∨ (c = '0' ∧ n = ⟨['0'], .zero, 1, 0, 0, true⟩) ∨
      (c.isDigit = true ∧ c ≠ '0' ∧ n = ⟨[c], .whole, 1, 0, 0, false⟩) := by
  unfold figStart at h
  by_cases e1 : c = '-'
  · simp only [e1, ite_true, Option.some.injEq] at h
    exact .inl ⟨e1, h.symm⟩
  · simp only [e1, ite_false] at h
    by_cases e2 : c = '0'
    · simp only [e2, ite_true, Option.some.injEq] at h
      exact .inr (.inl ⟨e2, h.symm⟩)
    · simp only [e2, ite_false] at h
      by_cases e3 : c.isDigit = true
      · simp only [e3, ite_true, Option.some.injEq] at h
        exact .inr (.inr ⟨e3, e2, h.symm⟩)
      · simp [e3] at h

private theorem step_value_fig (st : State) (hsp : st.spelling = .canonical) (hm : st.mode = .value) {c : Char}
    {n : Figure} (h : figStart c = some n) : step st c = some { st with mode := .number (.canonical n) } := by
  rcases figStart_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hd, h0, rfl⟩
  · simp [step, hm, stepValue, startValue, numStart, hsp]
  · simp [step, hm, stepValue, startValue, numStart, hsp]
  · have hb := digit_bounds hd
    have ne : ∀ x : Char, x.toNat < 48 ∨ 57 < x.toNat → c ≠ x := fun x hx e => by subst e; omega
    simp [step, hm, stepValue, startValue, numStart, hsp, ne ']' (by decide), ne 'n' (by decide), ne 't' (by decide),
      ne 'f' (by decide), ne '"' (by decide), ne '[' (by decide), ne '{' (by decide), ne '-' (by decide), h0, hd,
      ne ' ' (by decide), ne '\t' (by decide), ne '\n' (by decide), ne '\r' (by decide)]

private theorem run_value_tok (st : State) (hsp : st.spelling = .canonical) (hm : st.mode = .value) {t : List Char}
    {n : Figure} (h : tokRun t = some n) : run st t = some { st with mode := .number (.canonical n) } := by
  cases t with
  | nil => cases h
  | cons c cs =>
    simp only [tokRun] at h
    cases hs : figStart c with
    | none => rw [hs] at h; cases h
    | some n₀ =>
      rw [hs, Option.bind_some] at h
      rw [run_cons, step_value_fig st hsp hm hs, Option.bind_some]
      exact run_nrun st n₀ cs h

private theorem step_token {n n₁ : Figure} {c : Char} (e : n.step c = some n₁) : n₁.token = c :: n.token := by
  unfold Figure.step at e
  cases hp : n.phase <;> simp only [hp] at e <;> (repeat' split at e) <;> (cases e) <;> rfl

private theorem nrun_token : ∀ (n : Figure) (cs : List Char) {n' : Figure}, nrun n cs = some n' →
    n'.token = cs.reverse ++ n.token
  | n, [], n', h => by cases h; rfl
  | n, c :: cs, n', h => by
    simp only [nrun] at h
    cases e : n.step c with
    | none => rw [e] at h; cases h
    | some n₁ =>
      rw [e] at h
      rw [nrun_token n₁ cs h, step_token e]
      simp

private theorem tokRun_token {t : List Char} {n : Figure} (h : tokRun t = some n) : n.token = t.reverse := by
  cases t with
  | nil => cases h
  | cons c cs =>
    simp only [tokRun] at h
    cases hs : figStart c with
    | none => rw [hs] at h; cases h
    | some n₀ =>
      rw [hs, Option.bind_some] at h
      have h0 : n₀.token = [c] := by
        rcases figStart_cases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
      rw [nrun_token n₀ cs h, h0]
      simp

private theorem tokRun_append {xs : List Char} (hx : xs ≠ []) (ys : List Char) :
    tokRun (xs ++ ys) = (tokRun xs).bind (nrun · ys) := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hx
  simp only [List.cons_append, tokRun]
  cases figStart c with
  | none => rfl
  | some n => simp [nrun_append]

private theorem tokRun_lead (neg : Bool) {P : List Char} (hP : Lead P) :
    ∃ n, tokRun (sign neg ++ P) = some n ∧ n.phase = .whole ∧ n.whole = P.length := by
  obtain ⟨hne, hd, h0⟩ := hP
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := hd c List.mem_cons_self
  have hc0 : c ≠ '0' := fun e => h0 (by simp [e])
  have hcs : ∀ x ∈ cs, x.isDigit = true := fun x hx => hd x (List.mem_cons_of_mem _ hx)
  have hcm : c ≠ '-' := by rintro rfl; simp at hc
  cases neg
  · simp only [sign, Bool.false_eq_true, ite_false, List.nil_append, tokRun, figStart, hcm, hc0, hc, ite_true,
      ite_false, Option.bind_some]
    rw [nrun_whole cs _ rfl hcs]
    exact ⟨_, rfl, rfl, by simp; omega⟩
  · simp only [sign, ite_true, List.singleton_append, tokRun, figStart, Option.bind_some, nrun, Figure.step, hc0, hc,
      ite_true, ite_false]
    rw [nrun_whole cs _ rfl hcs]
    exact ⟨_, rfl, rfl, by simp; omega⟩

private theorem toDigits_lead {m : Nat} (hm : 0 < m) : Lead (Nat.toDigits 10 m) :=
  ⟨Nat.toDigits_ne_nil, fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h, toDigits_head?_ne_zero m hm⟩

private theorem toDigits_last {m : Nat} (hm : m % 10 ≠ 0) : (Nat.toDigits 10 m).getLast? ≠ some '0' := by
  rcases Nat.lt_or_ge m 10 with h | h
  · rw [Nat.toDigits_of_lt_base h]
    simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
    intro e
    rw [Nat.digitChar_eq_zero] at e
    omega
  · rw [Nat.toDigits_of_base_le (by decide) h, List.getLast?_concat]
    simp only [ne_eq, Option.some.injEq]
    intro e
    rw [Nat.digitChar_eq_zero] at e
    exact hm e

private theorem write_int_cases (z : Int) :
    (z = 0 ∧ (write (.integer z)).toList = ['0']) ∨
      ∃ P, Lead P ∧ (write (.integer z)).toList = sign (decide (z < 0)) ++ P := by
  simp only [write]
  rw [intToString_toList]
  by_cases hz : z = 0
  · subst hz; exact .inl ⟨rfl, by simp [Nat.toDigits_zero]⟩
  · right
    refine ⟨Nat.toDigits 10 z.natAbs, toDigits_lead (by omega), ?_⟩
    by_cases hn : z < 0
    · simp [sign, hn, show ¬ 0 ≤ z by omega]
    · simp [sign, hn, show 0 ≤ z by omega]

private theorem tokRun_int (z : Int) : (tokRun (write (.integer z)).toList).isSome := by
  rcases write_int_cases z with ⟨-, h⟩ | ⟨P, hP, h⟩
  · rw [h]; rfl
  · rw [h]
    obtain ⟨n, hn, -⟩ := tokRun_lead _ hP
    rw [hn]; rfl

private theorem write_dec_cases (d : Decimal) :
    (d.digits = 0 ∧ (write (.decimal d)).toList = sign d.negative ++ ['0', '.', '0']) ∨
      (Lead (Nat.toDigits 10 d.digits) ∧ (Nat.toDigits 10 d.digits).getLast? ≠ some '0' ∧
        (write (.decimal d)).toList = sign d.negative ++ body (Nat.toDigits 10 d.digits) d.exponent) := by
  by_cases h : d.digits = 0
  · left
    refine ⟨h, ?_⟩
    simp only [write, Decimal.text, h, ite_true, String.toList_ofList, sign]
    rfl
  · right
    refine ⟨toDigits_lead (Nat.pos_of_ne_zero h), toDigits_last (Decimal.digits_mod h), ?_⟩
    simp only [write, Decimal.text, h, ite_false, String.toList_ofList, sign, body]

private theorem nrun_next {n n' : Figure} {c : Char} (h : n.step c = some n') (cs : List Char) :
    nrun n (c :: cs) = nrun n' cs := by
  simp [nrun, h]

private theorem replicate_cons {α : Type} (a : α) (l : List α) : ∀ j : Nat,
    List.replicate j a ++ a :: l = a :: (List.replicate j a ++ l)
  | 0 => rfl
  | j + 1 => by simp only [List.replicate_succ, List.cons_append, replicate_cons a l j]

private theorem nrun_zeros : ∀ (j : Nat) (n : Figure), n.phase = .zeros → n.zeros + j ≤ 3 →
    nrun n (Decimal.zeros j) = some { n with token := Decimal.zeros j ++ n.token, zeros := n.zeros + j }
  | 0, n, _, _ => by simp [nrun, Decimal.zeros]
  | j + 1, n, hp, hj => by
    have e : Decimal.zeros (j + 1) = '0' :: Decimal.zeros j := by simp [Decimal.zeros, List.replicate_succ]
    have hs : n.step '0' = some { n with zeros := n.zeros + 1, token := '0' :: n.token, phase := .zeros } := by
      simp only [Figure.step, hp, ite_true, show n.zeros < 3 by omega]
    rw [e, nrun_next hs, nrun_zeros j _ rfl (by simp; omega)]
    simp only [Decimal.zeros, replicate_cons, show n.zeros + 1 + j = n.zeros + (j + 1) by omega, hp,
      List.cons_append]

private theorem sign_append_ne (neg : Bool) {xs : List Char} (h : xs ≠ []) : sign neg ++ xs ≠ [] := by
  cases neg <;> simp [sign, h]

private theorem step_point {n : Figure} (hp : n.phase = .whole) (hw : n.whole ≤ 16) :
    n.step '.' = some { n with token := '.' :: n.token, phase := .point } := by
  simp [Figure.step, hp, hw]

private theorem step_frac {n : Figure} (hp : n.phase = .point) {c : Char} (hc : c.isDigit = true) :
    n.step c = some { n with frac := 1, lastZero := c = '0', token := c :: n.token, phase := .fraction } := by
  simp [Figure.step, hp, hc]

private theorem step_e {n : Figure} (hp : n.phase = .fraction) (hw : n.whole = 1)
    (hz : (!n.lastZero || n.frac = 1) = true) :
    n.step 'e' = some { n with token := 'e' :: n.token, phase := .exponent } := by
  simp only [Figure.step, hp, show ('e' : Char).isDigit = false by decide, Bool.false_eq_true, ite_true,
    ite_false, hw]
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hz
  rw [ite_eq_left (by simp; omega)]

private theorem nrun_exp_digits {n : Figure} (hp : n.phase = .exponent) {P : List Char} (hP : Lead P) :
    (nrun n P).isSome := by
  obtain ⟨hne, hd, h0⟩ := hP
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := hd c List.mem_cons_self
  have hc0 : c ≠ '0' := fun e => h0 (by simp [e])
  have hcm : c ≠ '-' := by rintro rfl; simp at hc
  rw [nrun_next (n' := { n with token := c :: n.token, phase := .power })
    (by simp [Figure.step, hp, hcm, hc, hc0]),
    nrun_power cs _ rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
  rfl

private theorem nrun_exponent {n : Figure} (hp : n.phase = .exponent) (e : Int) (he : e ≠ 0) :
    (nrun n (toString e).toList).isSome := by
  rw [intToString_toList]
  have hP := toDigits_lead (m := e.natAbs) (by omega)
  by_cases h : 0 ≤ e
  · rw [ite_eq_left h, List.nil_append]
    exact nrun_exp_digits hp hP
  · rw [ite_eq_right h, List.singleton_append,
      nrun_next (n' := { n with token := '-' :: n.token, phase := .expMinus }) (by simp [Figure.step, hp])]
    obtain ⟨hne, hd, h0⟩ := hP
    obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
    rw [hcs] at hd h0 ⊢
    have hc := hd c List.mem_cons_self
    have hc0 : c ≠ '0' := fun e => h0 (by simp [e])
    rw [nrun_next (n' := { n with token := c :: '-' :: n.token, phase := .power })
      (by simp [Figure.step, hc, hc0]),
      nrun_power cs _ rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    rfl

private theorem lastZero_cons (f : Char) (F : List Char) :
    lastZeroOf (decide (f = '0')) F = decide ((f :: F).getLast? = some '0') := by
  cases F <;> simp [lastZeroOf, List.getLast?_cons]

private theorem tokRun_frac (neg : Bool) {P F : List Char} (hP : Lead P) (hlen : P.length ≤ 16) (hF : F ≠ [])
    (hFd : ∀ c ∈ F, c.isDigit = true) :
    ∃ n, tokRun (sign neg ++ P ++ '.' :: F) = some n ∧ n.phase = .fraction ∧ n.whole = P.length ∧
      n.frac = F.length ∧ n.lastZero = decide (F.getLast? = some '0') := by
  obtain ⟨n₁, h₁, hp₁, hw₁⟩ := tokRun_lead neg hP
  obtain ⟨f, F', rfl⟩ := List.exists_cons_of_ne_nil hF
  have hf := hFd f List.mem_cons_self
  have s1 := step_point hp₁ (show n₁.whole ≤ 16 by omega)
  have s2 := step_frac (n := { n₁ with token := '.' :: n₁.token, phase := .point }) rfl hf
  rw [tokRun_append (sign_append_ne neg hP.1), h₁, Option.bind_some, nrun_next s1, nrun_next s2,
    nrun_fraction F' _ rfl (fun x hx => hFd x (List.mem_cons_of_mem _ hx))]
  refine ⟨_, rfl, rfl, by simp [fracNum, hw₁], by simp [fracNum]; omega, ?_⟩
  simp only [fracNum]
  exact lastZero_cons f F'

private theorem step_small {n : Figure} (hp : n.phase = .pointZero ∨ n.phase = .zeros) {c : Char}
    (hc : c.isDigit = true) (hc0 : c ≠ '0') :
    n.step c = some { n with lastZero := false, token := c :: n.token, phase := .small } := by
  rcases hp with hp | hp <;> simp [Figure.step, hp, hc, hc0]

private theorem tokRun_zero (neg : Bool) : ∃ n, tokRun (sign neg ++ ['0', '.']) = some n ∧ n.phase = .pointZero := by
  cases neg <;> exact ⟨_, rfl, rfl⟩

private theorem tokRun_small (neg : Bool) {k : Nat} (hk : k ≤ 3) {D : List Char} (hD : Lead D) :
    (tokRun (sign neg ++ (['0', '.'] ++ Decimal.zeros k ++ D))).isSome := by
  obtain ⟨n₀, h₀, hp₀⟩ := tokRun_zero neg
  obtain ⟨hne, hd, h0⟩ := hD
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := hd c List.mem_cons_self
  have hc0 : c ≠ '0' := fun e => h0 (by simp [e])
  have hcs : ∀ x ∈ cs, x.isDigit = true := fun x hx => hd x (List.mem_cons_of_mem _ hx)
  rw [List.append_assoc ['0', '.'], ← List.append_assoc (sign neg), tokRun_append (sign_append_ne neg (by simp)), h₀,
    Option.bind_some]
  cases k with
  | zero =>
    rw [show Decimal.zeros 0 = [] from rfl, List.nil_append, nrun_next (step_small (.inl hp₀) hc hc0),
      nrun_small cs _ rfl hcs]
    rfl
  | succ j =>
    have s : n₀.step '0' = some { n₀ with zeros := 1, token := '0' :: n₀.token, phase := .zeros } := by
      simp [Figure.step, hp₀]
    have s2 := step_small (n := { { n₀ with zeros := 1, token := '0' :: n₀.token, phase := .zeros } with
      token := Decimal.zeros j ++ '0' :: n₀.token, zeros := 1 + j }) (.inr rfl) hc hc0
    rw [show Decimal.zeros (j + 1) = '0' :: Decimal.zeros j by simp [Decimal.zeros, List.replicate_succ],
      List.cons_append, nrun_next s, nrun_append, nrun_zeros j _ rfl (by simp; omega), Option.bind_some,
      nrun_next s2, nrun_small cs _ rfl hcs]
    rfl

private theorem lead_take {J : List Char} (hJ : Lead J) (k : Nat) : Lead (J.take (k + 1)) := by
  obtain ⟨hne, hd, h0⟩ := hJ
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨by simp, fun x hx => hd x (List.mem_of_mem_take hx), by simpa using h0⟩

private theorem tokRun_dec (d : Decimal) : (tokRun (write (.decimal d)).toList).isSome := by
  rcases write_dec_cases d with ⟨-, h⟩ | ⟨hJ, hl, h⟩
  · rw [h]
    cases d.negative <;> rfl
  · rw [h]
    generalize Nat.toDigits 10 d.digits = J at hJ hl
    generalize d.exponent = q
    generalize d.negative = neg
    have hn : 1 ≤ J.length := List.length_pos_iff.mpr hJ.1
    have hJd : ∀ c ∈ J, c.isDigit = true := hJ.2.1
    by_cases hs : -4 ≤ q + J.length - 1 ∧ q + J.length - 1 < 16
    · simp only [body]
      rw [ite_eq_left hs]
      by_cases h1 : q + J.length - 1 ≥ J.length - 1
      · rw [ite_eq_left h1]
        generalize hz : (q + ↑J.length - 1 - (↑J.length - 1)).toNat = z
        have hzd : ∀ c ∈ Decimal.zeros z, c.isDigit = true := by
          intro c hc
          simp only [Decimal.zeros, List.mem_replicate] at hc
          rw [hc.2]
          rfl
        obtain ⟨n, hn', -⟩ := tokRun_frac neg (lead_append hJ hzd)
          (by simp [Decimal.zeros]; omega) (F := ['0']) (by simp) (by simp)
        rw [← List.append_assoc, hn']
        rfl
      · rw [ite_eq_right h1]
        by_cases h2 : 0 ≤ q + J.length - 1
        · rw [ite_eq_left h2]
          generalize hs' : (q + ↑J.length - 1).toNat = s
          obtain ⟨n, hn', -⟩ := tokRun_frac neg (lead_take hJ s) (by simp; omega) (F := J.drop (s + 1))
            (by simp; omega) (fun x hx => hJd x (List.mem_of_mem_drop hx))
          rw [List.append_assoc, List.singleton_append, ← List.append_assoc, hn']
          rfl
        · rw [ite_eq_right h2]
          exact tokRun_small neg (by omega) hJ
    · rw [body_sci hs]
      obtain ⟨c, J', rfl⟩ := List.exists_cons_of_ne_nil hJ.1
      have hc := hJd c List.mem_cons_self
      have hc0 : c ≠ '0' := fun e => hJ.2.2 (by simp [e])
      have hc1 : Lead [c] := ⟨by simp, by simp [hc], by simpa using hc0⟩
      generalize he : q + ((c :: J').length : Int) - 1 = e at hs
      have he0 : e ≠ 0 := by omega
      have hM : ∃ M, (if (c :: J').length = 1 then ['0'] else (c :: J').drop 1) = M ∧ M ≠ [] ∧
          (∀ x ∈ M, x.isDigit = true) ∧ (!decide (M.getLast? = some '0') || decide (M.length = 1)) = true := by
        cases J' with
        | nil => exact ⟨['0'], rfl, by simp, by simp, by simp⟩
        | cons a J'' =>
          refine ⟨a :: J'', by simp, by simp, fun x hx => hJd x (List.mem_cons_of_mem _ hx), ?_⟩
          have : (a :: J'').getLast? ≠ some '0' := by
            rw [List.getLast?_cons] at hl ⊢
            simpa [List.getLast?_cons] using hl
          simp [this]
      obtain ⟨M, hMe, hMne, hMd, hMz⟩ := hM
      rw [hMe]
      obtain ⟨n, hn₁, hp, hw, hfr, hlz⟩ := tokRun_frac neg hc1 (by simp) hMne hMd
      have s := step_e hp (by simpa using hw) (by rw [hfr, hlz]; exact hMz)
      rw [show sign neg ++ ((c :: J').take 1 ++ ['.'] ++ M ++ ['e'] ++ (toString e).toList) =
          (sign neg ++ [c] ++ '.' :: M) ++ 'e' :: (toString e).toList by simp,
        tokRun_append (by simp [sign]), hn₁, Option.bind_some, nrun_next s]
      exact nrun_exponent rfl e he0

private theorem canonical_num_run (st : State) (hsp : st.spelling = .canonical) (hm : st.mode = .value) {v : Value}
    (hv : (∃ z, v = .integer z) ∨ (∃ d, v = .decimal d)) :
    ∃ st₁, run st (write v).toList = some st₁ ∧ flush st₁ = some (deliver st v) := by
  have hs : (tokRun (write v).toList).isSome := by
    rcases hv with ⟨z, rfl⟩ | ⟨d, rfl⟩
    · exact tokRun_int z
    · exact tokRun_dec d
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨_, run_value_tok st hsp hm hn, ?_⟩
  have hval : Figure.value? n = some v := value_of_write (by rw [tokRun_token hn, List.reverse_reverse]) hv
  simp [flush, Numeral.value?, hval]

private theorem num_run {st : State} {cs : List Char} {v : Value} (h : Number st.spelling cs v)
    (hm : st.mode = .value) : ∃ st₁, run st cs = some st₁ ∧ flush st₁ = some (deliver st v) := by
  cases hsp : st.spelling with
  | any => rw [hsp] at h; exact any_num_run h st hsp hm
  | canonical =>
    rw [hsp] at h
    obtain ⟨hv, rfl⟩ := h
    exact canonical_num_run st hsp hm hv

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
  exact mem_eq_of_key hnd ha' hb (Std.le_antisymm hab hba)

private theorem sortMembers_lt {l : List (String × Value)} (h : (l.map (·.1)).Nodup) :
    ((sortMembers l).map (·.1)).Pairwise (· < ·) := by
  have hnd : ((sortMembers l).map (·.1)).Nodup := ((sortMembers_perm l).map
    (fun x : String × Value => x.1)).nodup_iff.mpr h
  have hle := pairwise_sortMembers l
  rw [List.pairwise_map]
  rw [List.Nodup, List.pairwise_map] at hnd
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ => Std.lt_of_le_of_ne h1 h2

@[simp] private theorem arrange_nil (sp : Spelling) : arrange sp [] = [] := by
  cases sp <;> simp [arrange, sortMembers_eq_mergeSort]

private theorem perm_arrange (sp : Spelling) (ms : List (String × Value)) : (arrange sp ms).Perm ms := by
  cases sp with
  | any => exact sortMembers_perm ms
  | canonical => exact List.Perm.refl ms

private theorem arrange_eq {sp : Spelling} {ms sorted : List (String × Value)} (h : Ordered sp ms sorted) :
    arrange sp ms = sorted := by
  cases sp with
  | any => exact sortMembers_eq h.1 h.2
  | canonical => exact h.1.symm

private theorem ordered_arrange {sp : Spelling} {ms : List (String × Value)} (h : Keyed sp (ms.map (·.1))) :
    Ordered sp ms (arrange sp ms) := by
  cases sp with
  | any => exact ⟨sortMembers_perm ms, sortMembers_lt h⟩
  | canonical => exact ⟨rfl, h⟩

private theorem keyed_ordered {sp : Spelling} {ms sorted : List (String × Value)} (h : Ordered sp ms sorted) :
    Keyed sp (ms.map (·.1)) := by
  cases sp with
  | any => exact ((h.1.map (fun x : String × Value => x.1)).nodup_iff).mp (h.2.imp Std.ne_of_lt)
  | canonical =>
    obtain ⟨rfl, h⟩ := h
    exact h

private theorem perm_of_ordered {sp : Spelling} {ms sorted : List (String × Value)} (h : Ordered sp ms sorted) :
    sorted.Perm ms := by
  cases sp with
  | any => exact h.1
  | canonical => rw [h.1]

private theorem fresh_of_keyed {sp : Spelling} {ms₀ rest : List (String × Value)} {key : String} {v : Value}
    (h : Keyed sp ((ms₀.reverse ++ (key, v) :: rest).map (·.1))) : Fresh sp ms₀ key := by
  cases sp with
  | any =>
    intro hk
    simp only [Keyed, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at h
    exact h.2.2 key (by simpa [List.map_reverse] using hk) key List.mem_cons_self rfl
  | canonical =>
    intro m hm
    simp only [Keyed, List.map_append, List.map_cons, List.pairwise_append] at h
    have hm' : m ∈ ms₀ := List.mem_of_mem_head? hm
    exact h.2.2 m.1 (by simp only [List.map_reverse, List.mem_reverse, List.mem_map]; exact ⟨m, hm', rfl⟩) key
      List.mem_cons_self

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

private theorem deliver_array {st : State} {items : List Value} {fs : List Frame} (hf : st.frames = .array items :: fs)
    (v : Value) : deliver st v = { st with frames := .array (v :: items) :: fs, mode := .after } := by
  rcases st with ⟨sp, b, fs', r, m⟩
  simp only at hf
  subst hf
  rfl

private theorem deliver_table {st : State} {ms : List (String × Value)} {keys : Std.TreeSet String compare}
    {key : String} {fs : List Frame} (hf : st.frames = .table ms keys key :: fs) (v : Value) :
    deliver st v = { st with frames := .table ((key, v) :: ms) keys key :: fs, mode := .after } := by
  rcases st with ⟨sp, b, fs', r, m⟩
  simp only at hf
  subst hf
  rfl

private theorem deliver_reopen (st : State) (h : 0 < st.budget) (m : Mode) (v : Value) :
    deliver ⟨st.spelling, st.budget - 1 + 1, st.frames, st.result, m⟩ v = deliver st v := by
  rw [Nat.sub_add_cancel h]
  exact deliver_mode st m v

mutual

private theorem val_run {sp : Spelling} : ∀ {cs : List Char} {v : Value}, Val sp cs v → ∀ (st : State),
    st.spelling = sp → st.mode = .value → v.depth ≤ st.budget →
    ∃ st₁, run st cs = some st₁ ∧ flush st₁ = some (deliver st v)
  | _, _, .null, st, _, hm, _ => ⟨_, run_word st hm .null, flush_after (mode_deliver _ _)⟩
  | _, _, .true, st, _, hm, _ => ⟨_, run_word st hm .true, flush_after (mode_deliver _ _)⟩
  | _, _, .false, st, _, hm, _ => ⟨_, run_word st hm .false, flush_after (mode_deliver _ _)⟩
  | _, _, .number h, st, hsp, hm, _ => num_run (by rw [hsp]; exact h) hm
  | _, _, .string h, st, hsp, hm, _ => ⟨_, str_run (by rw [hsp]; exact h) hm, flush_after (mode_deliver _ _)⟩
  | _, _, .emptyArray (w := w) hw, st, hsp, hm, hd => by
    have hlt : 0 < st.budget := by
      rw [depth_array] at hd
      omega
    refine ⟨deliver st (.array #[]), ?_, flush_after (mode_deliver _ _)⟩
    have s : step st '[' =
        some { st with budget := st.budget - 1, frames := .array [] :: st.frames, mode := .value } := by
      simp [step, hm, stepValue, startValue, openFrame, hlt]
    rw [List.cons_append, run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inl rfl) (by rw [hsp]; exact hw)]
    simp [run_cons, step, stepValue, closeArray]
    exact deliver_reopen st hlt _ _
  | _, _, .array (a := a) (cs := cs) (b := b) (vs := vs) ha he hb, st, hsp, hm, hd => by
    have hlt : 0 < st.budget := by
      rw [depth_array] at hd
      omega
    refine ⟨deliver st (.array vs.toArray), ?_, flush_after (mode_deliver _ _)⟩
    have s : step st '[' =
        some { st with budget := st.budget - 1, frames := .array [] :: st.frames, mode := .value } := by
      simp [step, hm, stepValue, startValue, openFrame, hlt]
    rw [show ('[' :: a ++ cs ++ b ++ [']'] : List Char) = '[' :: (a ++ (cs ++ (b ++ [']']))) by simp, run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inl rfl) (by rw [hsp]; exact ha)]
    simp only [Option.bind_some]
    obtain ⟨st₁, h₁, h₂⟩ := elements_run he
      { st with budget := st.budget - 1, frames := .array [] :: st.frames, mode := .value } [] st.frames hsp rfl rfl
      (fun x hx => by
        have := le_itemsDepth hx
        rw [depth_array] at hd
        simp at hd ⊢
        omega)
    rw [run_append, h₁]
    simp only [Option.bind_some]
    rw [flush_sep h₂ (by rw [hsp]; exact hb) (c := ']') rfl [], run_append,
      run_gap (Or.inr (Or.inr (Or.inr rfl))) (by rw [hsp]; exact hb)]
    simp [run_cons, step, stepAfter, closeArray]
    exact deliver_reopen st hlt _ _
  | _, _, .emptyTable (w := w) hw, st, hsp, hm, hd => by
    have hlt : 0 < st.budget := by
      rw [depth_table] at hd
      omega
    refine ⟨deliver st (.table #[]), ?_, flush_after (mode_deliver _ _)⟩
    have s : step st '{' =
        some { st with budget := st.budget - 1, frames := .table [] {} "" :: st.frames, mode := .key } := by
      simp [step, hm, stepValue, startValue, openFrame, hlt]
    rw [List.cons_append, run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inr (Or.inl rfl)) (by rw [hsp]; exact hw)]
    simp [run_cons, step, stepKey, closeTable]
    exact deliver_reopen st hlt _ _
  | _, _, .table (a := a) (cs := cs) (b := b) (ms := ms) (sorted := sorted) ha hms hb hord, st, hsp, hm, hd => by
    have hlt : 0 < st.budget := by
      rw [depth_table] at hd
      omega
    refine ⟨deliver st (.table sorted.toArray), ?_, flush_after (mode_deliver _ _)⟩
    have s : step st '{' =
        some { st with budget := st.budget - 1, frames := .table [] {} "" :: st.frames, mode := .key } := by
      simp [step, hm, stepValue, startValue, openFrame, hlt]
    rw [show ('{' :: a ++ cs ++ b ++ ['}'] : List Char) = '{' :: (a ++ (cs ++ (b ++ ['}']))) by simp, run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inr (Or.inl rfl)) (by rw [hsp]; exact ha)]
    simp only [Option.bind_some]
    obtain ⟨st₁, keys', p', h₁, h₂, -⟩ := members_run hms
      { st with budget := st.budget - 1, frames := .table [] {} "" :: st.frames, mode := .key }
      [] {} "" st.frames hsp rfl rfl (keyMem_empty sp) (by simpa using keyed_ordered hord)
      (fun x hx => by
        have := le_membersDepth ((perm_of_ordered hord).symm.subset hx)
        rw [depth_table] at hd
        simp at hd ⊢
        omega)
    rw [run_append, h₁]
    simp only [Option.bind_some]
    rw [flush_sep h₂ (by rw [hsp]; exact hb) (c := '}') rfl [], run_append,
      run_gap (Or.inr (Or.inr (Or.inr rfl))) (by rw [hsp]; exact hb)]
    have hord' : Ordered st.spelling ms sorted := by rw [hsp]; exact hord
    simp [run_cons, step, stepAfter, closeTable, arrange_eq hord']
    exact deliver_reopen st hlt _ _

private theorem elements_run {sp : Spelling} : ∀ {cs : List Char} {vs : List Value}, Elements sp cs vs →
    ∀ (st : State) (items : List Value) (fs : List Frame), st.spelling = sp → st.mode = .value →
    st.frames = .array items :: fs → (∀ x ∈ vs, x.depth ≤ st.budget) →
    ∃ st₁, run st cs = some st₁ ∧
      flush st₁ = some { st with frames := .array (vs.reverse ++ items) :: fs, mode := .after }
  | _, _, .last hv, st, items, fs, hsp, hm, hf, hd => by
    obtain ⟨st₁, h₁, h₂⟩ := val_run hv st hsp hm (hd _ List.mem_cons_self)
    exact ⟨st₁, h₁, by rw [h₂, deliver_array hf]; simp⟩
  | _, _, .cons (cs := cs) (a := a) (b := b) (rest := rest) (v := v) (vs := vs) hv ha hb hr, st, items, fs, hsp, hm,
      hf, hd => by
    obtain ⟨st₁, h₁, h₂⟩ := val_run hv st hsp hm (hd _ List.mem_cons_self)
    rw [deliver_array hf] at h₂
    rw [show (cs ++ a ++ ',' :: b ++ rest : List Char) = cs ++ (a ++ ',' :: (b ++ rest)) by simp, run_append, h₁]
    simp only [Option.bind_some]
    rw [flush_sep h₂ (by rw [hsp]; exact ha) (c := ',') rfl, run_append,
      run_gap (Or.inr (Or.inr (Or.inr rfl))) (by rw [hsp]; exact ha)]
    simp only [Option.bind_some]
    have s : step { st with frames := .array (v :: items) :: fs, mode := .after } ',' =
        some { st with frames := .array (v :: items) :: fs, mode := .value } := by
      simp [step, stepAfter]
    rw [run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inl rfl) (by rw [hsp]; exact hb)]
    simp only [Option.bind_some]
    obtain ⟨st₄, h₄, h₅⟩ := elements_run hr { st with frames := .array (v :: items) :: fs, mode := .value }
      (v :: items) fs hsp rfl rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    exact ⟨st₄, h₄, by rw [h₅]; simp⟩

private theorem members_run {sp : Spelling} : ∀ {cs : List Char} {ms : List (String × Value)}, Members sp cs ms →
    ∀ (st : State) (ms₀ : List (String × Value)) (keys : Std.TreeSet String compare) (pending : String)
    (fs : List Frame), st.spelling = sp → st.mode = .key → st.frames = .table ms₀ keys pending :: fs →
    KeyMem sp keys (ms₀.map (·.1)) → Keyed sp ((ms₀.reverse ++ ms).map (·.1)) →
    (∀ x ∈ ms, x.2.depth ≤ st.budget) →
    ∃ st₁ keys' pending', run st cs = some st₁ ∧
      flush st₁ = some { st with frames := .table (ms.reverse ++ ms₀) keys' pending' :: fs, mode := .after } ∧
      KeyMem sp keys' ((ms.reverse ++ ms₀).map (·.1))
  | _, _, .last (k := k) (a := a) (b := b) (cs := cs) (key := key) (v := v) hk ha hb hv, st, ms₀, keys, pending, fs,
      hsp, hm, hf, hkeys, hkd, hd => by
    obtain ⟨keys₁, hk₁, hkm⟩ := key_run (by rw [hsp]; exact hk) hm hf (by rw [hsp]; exact fresh_of_keyed hkd)
      (by rw [hsp]; exact hkeys)
    rw [show (k ++ a ++ ':' :: b ++ cs : List Char) = k ++ (a ++ ':' :: (b ++ cs)) by simp, run_append, hk₁]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inr (Or.inr (Or.inl rfl))) (by rw [hsp]; exact ha)]
    simp only [Option.bind_some]
    have s : step { st with frames := .table ms₀ keys₁ key :: fs, mode := .colon } ':' =
        some { st with frames := .table ms₀ keys₁ key :: fs, mode := .value } := by
      simp [step, stepColon]
    rw [run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inl rfl) (by rw [hsp]; exact hb)]
    simp only [Option.bind_some]
    obtain ⟨st₁, h₁, h₂⟩ := val_run hv { st with frames := .table ms₀ keys₁ key :: fs, mode := .value } hsp rfl
      (hd _ List.mem_cons_self)
    refine ⟨st₁, keys₁, key, h₁, ?_, ?_⟩
    · rw [h₂, deliver_table rfl]
      simp
    · rw [hsp] at hkm
      simpa using hkm
  | _, _, .cons (k := k) (a := a) (b := b) (cs := cs) (c := c) (d := d) (rest := rest) (key := key) (v := v)
      (ms := ms) hk ha hb hv hc hd' hr, st, ms₀, keys, pending, fs, hsp, hm, hf, hkeys, hkd, hd => by
    obtain ⟨keys₁, hk₁, hkm⟩ := key_run (by rw [hsp]; exact hk) hm hf (by rw [hsp]; exact fresh_of_keyed hkd)
      (by rw [hsp]; exact hkeys)
    rw [show (k ++ a ++ ':' :: b ++ cs ++ c ++ ',' :: d ++ rest : List Char) =
      k ++ (a ++ ':' :: (b ++ (cs ++ (c ++ ',' :: (d ++ rest))))) by simp, run_append, hk₁]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inr (Or.inr (Or.inl rfl))) (by rw [hsp]; exact ha)]
    simp only [Option.bind_some]
    have s : step { st with frames := .table ms₀ keys₁ key :: fs, mode := .colon } ':' =
        some { st with frames := .table ms₀ keys₁ key :: fs, mode := .value } := by
      simp [step, stepColon]
    rw [run_cons, s]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inl rfl) (by rw [hsp]; exact hb)]
    simp only [Option.bind_some]
    obtain ⟨st₁, h₁, h₂⟩ := val_run hv { st with frames := .table ms₀ keys₁ key :: fs, mode := .value } hsp rfl
      (hd _ List.mem_cons_self)
    rw [deliver_table rfl] at h₂
    rw [run_append, h₁]
    simp only [Option.bind_some]
    rw [flush_sep h₂ (by rw [hsp]; exact hc) (c := ',') rfl, run_append,
      run_gap (Or.inr (Or.inr (Or.inr rfl))) (by rw [hsp]; exact hc)]
    simp only [Option.bind_some]
    have s2 : step { st with frames := .table ((key, v) :: ms₀) keys₁ key :: fs, mode := .after } ',' =
        some { st with frames := .table ((key, v) :: ms₀) keys₁ key :: fs, mode := .key } := by
      simp [step, stepAfter]
    rw [run_cons, s2]
    simp only [Option.bind_some]
    rw [run_append, run_gap (Or.inr (Or.inl rfl)) (by rw [hsp]; exact hd')]
    simp only [Option.bind_some]
    obtain ⟨st₄, keys', p', h₄, h₅, h₆⟩ := members_run hr
      { st with frames := .table ((key, v) :: ms₀) keys₁ key :: fs, mode := .key } ((key, v) :: ms₀) keys₁ key fs
      hsp rfl rfl (by rw [hsp] at hkm; simpa using hkm) (by simpa using hkd)
      (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    refine ⟨st₄, keys', p', h₄, by rw [h₅]; simp, by simpa using h₆⟩

end

private theorem text_run {sp : Spelling} {d : Nat} {cs : List Char} {v : Value} (h : Text sp cs v)
    (hd : v.depth ≤ d) : (run (start sp d) cs).bind finish = some v := by
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := h
  rw [run_append, run_append, run_gap (Or.inl rfl) ha]
  simp only [Option.bind_some]
  obtain ⟨st₁, h₁, h₂⟩ := val_run hb (start sp d) rfl rfl (by simpa [start] using hd)
  rw [h₁]
  simp only [Option.bind_some]
  cases c with
  | nil => simp [finish, h₂, done, deliver, start]
  | cons x c' =>
    rw [run_flush h₂ (gap_number ((gap_iff.mp hc) x List.mem_cons_self)),
      run_gap (Or.inr (Or.inr (Or.inr (mode_deliver _ _)))) (by simpa [start] using hc)]
    simp [finish, flush, done, deliver, start]

private theorem chars_append : ∀ {t held : List Char}, Chars t held → ∀ {t' held' : List Char}, Chars t' held' →
    Chars (t ++ t') (held ++ held')
  | _, _, .nil, _, _, h => h
  | _, _, .plain h1 h2 h3 ht, _, _, h => .plain h1 h2 h3 (chars_append ht h)
  | _, _, .escape he ht, _, _, h => .escape he (chars_append ht h)
  | _, _, .unicode hu hr ht, _, _, h => .unicode hu hr (chars_append ht h)
  | _, _, .surrogates hh h1 h2 hl h3 h4 ht, _, _, h => .surrogates hh h1 h2 hl h3 h4 (chars_append ht h)

private def hexOf (ds : List Char) : Option Nat := ds.foldlM (fun acc c => (hexValue? c).map (acc * 16 + ·)) 0

private def AnyStrPre (tok : List Char) (held : String) : Escape → Prop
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

private def fracText : Option (List Char) → List Char
  | none => []
  | some f => '.' :: f.reverse

private def FracOk : Option (List Char) → Prop
  | none => True
  | some f => Digits f.reverse

private def AnyNumPre (tok : List Char) (n : Num) : Prop :=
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

private theorem anyStrPre_step {tok : List Char} {held : String} {e : Escape} {c : Char} {held' : String} {e' : Escape}
    (h : AnyStrPre tok held e) (hq : e = .none → c ≠ '"') (hs : anyChar held e c = some (held', e')) :
    AnyStrPre (tok ++ [c]) held' e' := by
  cases e with
  | none =>
    have hq' := hq rfl
    by_cases h1 : c = '\\'
    · subst h1
      simp [anyChar] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨tok, rfl, h⟩
    · by_cases h2 : c.toNat < 0x20
      · simp [anyChar, h1, h2] at hs
      · simp [anyChar, h1, h2] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have := chars_append h (Chars.plain (Nat.le_of_not_lt h2) hq' h1 Chars.nil)
        simpa [AnyStrPre] using this
  | backslash =>
    obtain ⟨t, rfl, ht⟩ := h
    by_cases h1 : c = 'u'
    · subst h1
      simp [anyChar] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨t, [], by simp, ht, rfl, rfl, by omega, by omega, by omega⟩
    · simp only [anyChar, h1, ite_false] at hs
      cases hu : unescape? c with
      | none => simp [hu] at hs
      | some d =>
        simp [hu] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have := chars_append ht (Chars.escape (t := []) (held := []) hu Chars.nil)
        simpa [AnyStrPre] using this
  | unicode n code =>
    obtain ⟨t, ds, rfl, ht, hds, hlen, hn, h2, h3⟩ := h
    have hb := hexOf_lt hds
    cases hx : hexValue? c with
    | none => simp [anyChar, hx] at hs
    | some x =>
      have hxl := hexValue_lt hx
      have hds' : hexOf (ds ++ [c]) = some (code * 16 + x) := by simp [hexOf_snoc, hds, hx]
      simp only [anyChar, hx] at hs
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
            simp only [AnyStrPre]
            rw [show t ++ '\\' :: 'u' :: ds ++ [c] = t ++ ['\\', 'u', a, b, c', d] by simp [← he]]
            simpa using this
  | high h =>
    obtain ⟨t, ds, rfl, ht, hds, hlen, h1, h2⟩ := h
    by_cases k : c = '\\'
    · subst k
      simp [anyChar] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨t, ds, by simp, ht, hds, hlen, h1, h2⟩
    · simp [anyChar, k] at hs
  | highBackslash h =>
    obtain ⟨t, ds, rfl, ht, hds, hlen, h1, h2⟩ := h
    by_cases k : c = 'u'
    · subst k
      simp [anyChar] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨t, ds, [], by simp, ht, hds, hlen, h1, h2, rfl, rfl, by omega, by omega, by omega, by omega⟩
    · simp [anyChar, k] at hs
  | low h n code =>
    obtain ⟨t, ds, ds', rfl, ht, hds, hlen, h1, h2, hds2, hlen', hn, q1, q2, q3⟩ := h
    have hb := hexOf_lt hds2
    cases hx : hexValue? c with
    | none => simp [anyChar, hx] at hs
    | some x =>
      have hxl := hexValue_lt hx
      have hds'' : hexOf (ds' ++ [c]) = some (code * 16 + x) := by simp [hexOf_snoc, hds2, hx]
      simp only [anyChar, hx] at hs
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
            simp only [AnyStrPre]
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

private theorem anyNumPre_number {tok : List Char} {n : Num} (h : AnyNumPre tok n)
    (hc : canEnd n.phase = true) : Rfc8259.Number tok n.value := by
  obtain ⟨body, rfl, hph⟩ := h
  cases hp : n.phase <;> rw [hp] at hph <;> simp [canEnd, hp] at hc
  · obtain ⟨rfl, hw, hf, hpw, -⟩ := hph
    exact ⟨n.negative, ['0'], [], [], none, none, by simp, whole_single (by decide), .none, .none,
      by simp [Num.value, hw, hf, hpw]⟩
  · obtain ⟨rfl, hw, -, hf, hpw, -⟩ := hph
    exact ⟨n.negative, n.whole.reverse, [], [], none, none, by simp, hw, .none, .none, by simp [Num.value, hf, hpw]⟩
  · obtain ⟨f, hf, rfl, hw, hd, hpw, -⟩ := hph
    exact ⟨n.negative, n.whole.reverse, fracText n.fraction, [], n.fraction.map List.reverse, none, by simp,
      hw, fraction_of_fracOk (by rw [hf]; exact hd), .none, by simp [Num.value, hpw]⟩
  · obtain ⟨e, s, p, he, hs, hpw, rfl, hw, hfr, hd⟩ := hph
    rcases hs with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · exact ⟨n.negative, n.whole.reverse, fracText n.fraction, e :: p.reverse, n.fraction.map List.reverse,
        some (digitsValue p.reverse), by simp, hw, fraction_of_fracOk hfr, .plain he hd,
        by simp [Num.value, hpw, hm]⟩
    · exact ⟨n.negative, n.whole.reverse, fracText n.fraction, e :: '+' :: p.reverse, n.fraction.map List.reverse,
        some (digitsValue p.reverse), by simp, hw, fraction_of_fracOk hfr, .plus he hd,
        by simp [Num.value, hpw, hm]⟩
    · exact ⟨n.negative, n.whole.reverse, fracText n.fraction, e :: '-' :: p.reverse, n.fraction.map List.reverse,
        some (-(digitsValue p.reverse : Int)), by simp, hw, fraction_of_fracOk hfr, .minus he hd,
        by simp [Num.value, hpw, hm]⟩

private theorem exp_cases {c : Char} (h : isExp c = true) : c = 'e' ∨ c = 'E' := by
  simpa [isExp] using h

private theorem anyNumPre_step {tok : List Char} {n n' : Num} {c : Char} (h : AnyNumPre tok n)
    (hs : n.step c = some n') : AnyNumPre (tok ++ [c]) n' := by
  obtain ⟨body, rfl, hph⟩ := h
  unfold Num.step at hs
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


private def escPart : Escape → List Char
  | .none => []
  | .backslash => ['\\']
  | .unicode n code => '\\' :: 'u' :: hexDigits n code
  | _ => []

private def Mant (M : List Char) : Prop :=
  M = ['0'] ∨ (M ≠ [] ∧ (∀ x ∈ M, x.isDigit = true) ∧ M.getLast? ≠ some '0')

private def NumOk (n : Figure) : Prop :=
  ∃ neg : Bool, match n.phase with
  | .minus => neg = true ∧ n.token.reverse = ['-']
  | .zero => n.token.reverse = sign neg ++ ['0']
  | .whole => ∃ P, Lead P ∧ n.token.reverse = sign neg ++ P ∧ n.whole = P.length
  | .pointZero => n.token.reverse = sign neg ++ ['0', '.']
  | .point => ∃ P, Lead P ∧ P.length ≤ 16 ∧ n.token.reverse = sign neg ++ P ++ ['.'] ∧ n.whole = P.length
  | .zeros => 1 ≤ n.zeros ∧ n.zeros ≤ 3 ∧ n.token.reverse = sign neg ++ ['0', '.'] ++ Decimal.zeros n.zeros
  | .small => ∃ k D, k ≤ 3 ∧ Lead D ∧ n.token.reverse = sign neg ++ ['0', '.'] ++ Decimal.zeros k ++ D ∧
      n.lastZero = decide (D.getLast? = some '0')
  | .fraction => ∃ P F, Lead P ∧ P.length ≤ 16 ∧ F ≠ [] ∧ (∀ c ∈ F, c.isDigit = true) ∧
      n.token.reverse = sign neg ++ P ++ '.' :: F ∧ n.whole = P.length ∧ n.frac = F.length ∧
      n.lastZero = decide (F.getLast? = some '0')
  | .exponent => ∃ c M, c.isDigit = true ∧ c ≠ '0' ∧ Mant M ∧ n.token.reverse = sign neg ++ c :: '.' :: M ++ ['e']
  | .expMinus => ∃ c M, c.isDigit = true ∧ c ≠ '0' ∧ Mant M ∧
      n.token.reverse = sign neg ++ c :: '.' :: M ++ ['e', '-']
  | .power => ∃ c M E, ∃ minus : Bool, c.isDigit = true ∧ c ≠ '0' ∧ Mant M ∧ Lead E ∧
      n.token.reverse = sign neg ++ c :: '.' :: M ++ 'e' :: (sign minus ++ E)

private def EscOk : Escape → Order → Prop
  | .none, _ => True
  | .backslash, o => floor o ≤ 0x2029
  | .unicode n code, o => n ≤ 3 ∧ ∃ x, uCode x = true ∧ floor o ≤ x ∧ x / 16 ^ (4 - n) = code
  | _, _ => False


private theorem numOk_step {n n' : Figure} {c : Char} (h : n.step c = some n') (hn : NumOk n) : NumOk n' := by
  obtain ⟨neg, hn⟩ := hn
  unfold Figure.step at h
  cases hp : n.phase <;> simp only [hp] at h hn
  case minus =>
    obtain ⟨rfl, ht⟩ := hn
    split at h
    · cases h
      rename_i h0
      exact ⟨true, by simp [ht, h0, sign]⟩
    · split at h
      · cases h
        rename_i h0 hd
        exact ⟨true, [c], ⟨by simp, by simp [hd], by simpa using h0⟩, by simp [ht, sign], rfl⟩
      · cases h
  case zero =>
    split at h
    · cases h
      rename_i h0
      exact ⟨neg, by simp [hn, h0]⟩
    · cases h
  case whole =>
    obtain ⟨P, hP, ht, hw⟩ := hn
    split at h
    · cases h
      rename_i hd
      exact ⟨neg, P ++ [c], lead_append hP (by simp [hd]), by simp [ht], by simp [hw]⟩
    · split at h
      · split at h
        · cases h
          rename_i h0 hw16
          exact ⟨neg, P, hP, by omega, by simp [ht, h0], hw⟩
        · cases h
      · cases h
  case pointZero =>
    split at h
    · cases h
      rename_i h0
      exact ⟨neg, by simp, by simp, by simp [hn, h0, Decimal.zeros]⟩
    · split at h
      · cases h
        rename_i h0 hd
        exact ⟨neg, 0, [c], by simp, ⟨by simp, by simp [hd], by simpa using h0⟩, by simp [hn, Decimal.zeros],
          by simp [h0]⟩
      · cases h
  case point =>
    obtain ⟨P, hP, hl, ht, hw⟩ := hn
    split at h
    · cases h
      rename_i hd
      exact ⟨neg, P, [c], hP, hl, by simp, by simp [hd], by simp [ht], hw, rfl, by simp⟩
    · cases h
  case zeros =>
    obtain ⟨h1, h3, ht⟩ := hn
    split at h
    · split at h
      · cases h
        rename_i h0 hz
        refine ⟨neg, by simp, by simp; omega, ?_⟩
        simp [ht, h0, Decimal.zeros, List.replicate_succ']
      · cases h
    · split at h
      · cases h
        rename_i h0 hd
        exact ⟨neg, n.zeros, [c], h3, ⟨by simp, by simp [hd], by simpa using h0⟩, by simp [ht], by simp [h0]⟩
      · cases h
  case small =>
    obtain ⟨k, D, hk, hD, ht, hz⟩ := hn
    split at h
    · cases h
      rename_i hd
      exact ⟨neg, k, D ++ [c], hk, lead_append hD (by simp [hd]), by simp [ht], by simp⟩
    · cases h
  case fraction =>
    obtain ⟨P, F, hP, hl, hF, hFd, ht, hw, hfr, hz⟩ := hn
    split at h
    · cases h
      rename_i hd
      refine ⟨neg, P, F ++ [c], hP, hl, by simp, fun x hx => ?_, by simp [ht], hw, by simp [hfr], by simp⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact hFd x hx
      · simp at hx
        rw [hx]
        exact hd
    · split at h
      · split at h
        · cases h
          rename_i _ he hc
          obtain ⟨hw1, hzf⟩ := hc
          have hP1 : P.length = 1 := by omega
          obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hP1
          refine ⟨neg, p, F, hP.2.1 p (by simp), by simpa using hP.2.2, ?_, by simp [ht, he]⟩
          rw [hz, hfr] at hzf
          by_cases hl0 : F.getLast? = some '0'
          · left
            simp only [hl0, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hzf
            obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hzf
            simp at hl0
            rw [hl0]
          · exact .inr ⟨hF, hFd, hl0⟩
        · cases h
      · cases h
  case exponent =>
    obtain ⟨d, M, hd, hd0, hM, ht⟩ := hn
    split at h
    · cases h
      rename_i hm
      exact ⟨neg, d, M, hd, hd0, hM, by simp [ht, hm]⟩
    · split at h
      · cases h
        rename_i _ hc
        exact ⟨neg, d, M, [c], false, hd, hd0, hM, ⟨by simp, by simp [hc.1], by simpa using hc.2⟩,
          by simp [ht, sign]⟩
      · cases h
  case expMinus =>
    obtain ⟨d, M, hd, hd0, hM, ht⟩ := hn
    split at h
    · cases h
      rename_i hc
      exact ⟨neg, d, M, [c], true, hd, hd0, hM, ⟨by simp, by simp [hc.1], by simpa using hc.2⟩, by simp [ht, sign]⟩
    · cases h
  case power =>
    obtain ⟨d, M, E, minus, hd, hd0, hM, hE, ht⟩ := hn
    split at h
    · cases h
      rename_i hc
      exact ⟨neg, d, M, E ++ [c], minus, hd, hd0, hM, lead_append hE (by simp [hc]), by simp [ht]⟩
    · cases h

private theorem value_write {n : Figure} {v : Value} (h : Figure.value? n = some v) :
    (write v).toList = n.token.reverse := by
  rw [Figure.value?_eq] at h
  split at h
  · split at h
    · rename_i he
      cases h
      rwa [← Value.render_eq_write]
    · cases h
  · cases h

private theorem write_number {v : Value} {c : Char} {t : List Char} (hw : (write v).toList = c :: t)
    (hc : c = '-' ∨ c.isDigit = true) : (∃ z, v = .integer z) ∨ (∃ d, v = .decimal d) := by
  cases v with
  | integer z => exact .inl ⟨z, rfl⟩
  | decimal d => exact .inr ⟨d, rfl⟩
  | null =>
    have e : (write .null).toList = ['n', 'u', 'l', 'l'] := rfl
    rw [e] at hw
    cases hw
    exact absurd hc (by decide)
  | boolean b =>
    cases b
    · have e : (write (.boolean false)).toList = ['f', 'a', 'l', 's', 'e'] := rfl
      rw [e] at hw
      cases hw
      exact absurd hc (by decide)
    · have e : (write (.boolean true)).toList = ['t', 'r', 'u', 'e'] := rfl
      rw [e] at hw
      cases hw
      exact absurd hc (by decide)
  | string s =>
    rw [show write (.string s) = stringText s from rfl, stringText_toList] at hw
    cases hw
    exact absurd hc (by decide)
  | array a =>
    obtain ⟨items⟩ := a
    rw [show (write (.array ⟨items⟩)).toList = '[' :: ((writeItems items).toList ++ [']']) by
      simp [write, String.toList_append]] at hw
    cases hw
    exact absurd hc (by decide)
  | table a =>
    obtain ⟨ms⟩ := a
    rw [show (write (.table ⟨ms⟩)).toList = '{' :: ((writeMembers ms).toList ++ ['}']) by
      simp [write, String.toList_append]] at hw
    cases hw
    exact absurd hc (by decide)

private theorem numOk_head {n : Figure} (hn : NumOk n) :
    ∃ c t, n.token.reverse = c :: t ∧ (c = '-' ∨ c.isDigit = true) := by
  obtain ⟨neg, hn⟩ := hn
  have key : ∀ (d : Char) (t : List Char), d.isDigit = true → n.token.reverse = sign neg ++ d :: t →
      ∃ c t, n.token.reverse = c :: t ∧ (c = '-' ∨ c.isDigit = true) := by
    intro d t hd ht
    cases neg
    · exact ⟨d, t, ht, .inr hd⟩
    · exact ⟨'-', d :: t, ht, .inl rfl⟩
  have lead_cons : ∀ {P : List Char}, Lead P → ∃ d t, P = d :: t ∧ d.isDigit = true := fun hP => by
    obtain ⟨d, t, rfl⟩ := List.exists_cons_of_ne_nil hP.1
    exact ⟨d, t, rfl, hP.2.1 d List.mem_cons_self⟩
  cases hp : n.phase <;> simp only [hp] at hn
  case minus => exact ⟨'-', [], hn.2, .inl rfl⟩
  case zero => exact key '0' [] rfl hn
  case whole =>
    obtain ⟨P, hP, ht, -⟩ := hn
    obtain ⟨d, t, rfl, hd⟩ := lead_cons hP
    exact key d t hd ht
  case pointZero => exact key '0' ['.'] rfl hn
  case point =>
    obtain ⟨P, hP, -, ht, -⟩ := hn
    obtain ⟨d, t, rfl, hd⟩ := lead_cons hP
    exact key d (t ++ ['.']) hd (by rw [ht]; simp)
  case zeros => exact key '0' ('.' :: Decimal.zeros n.zeros) rfl (by rw [hn.2.2]; simp)
  case small =>
    obtain ⟨k, D, -, -, ht, -⟩ := hn
    exact key '0' ('.' :: (Decimal.zeros k ++ D)) rfl (by rw [ht]; simp)
  case fraction =>
    obtain ⟨P, F, hP, -, -, -, ht, -⟩ := hn
    obtain ⟨d, t, rfl, hd⟩ := lead_cons hP
    exact key d (t ++ '.' :: F) hd (by rw [ht]; simp)
  case exponent =>
    obtain ⟨d, M, hd, -, -, ht⟩ := hn
    exact key d ('.' :: M ++ ['e']) hd (by rw [ht]; simp)
  case expMinus =>
    obtain ⟨d, M, hd, -, -, ht⟩ := hn
    exact key d ('.' :: M ++ ['e', '-']) hd (by rw [ht]; simp)
  case power =>
    obtain ⟨d, M, E, minus, hd, -, -, -, ht⟩ := hn
    exact key d ('.' :: M ++ 'e' :: (sign minus ++ E)) hd (by rw [ht]; simp)

private theorem figure_number {n : Figure} {v : Value} (hn : NumOk n) (h : Figure.value? n = some v) :
    Number .canonical n.token.reverse v := by
  have hw := value_write h
  obtain ⟨c, t, ht, hc⟩ := numOk_head hn
  exact ⟨write_number (hw.trans ht) hc, hw.symm⟩

private theorem figStart_ok {c : Char} {n : Figure} (h : figStart c = some n) : NumOk n ∧ n.token.reverse = [c] := by
  rcases figStart_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hd, h0, rfl⟩
  · exact ⟨⟨true, rfl, rfl⟩, rfl⟩
  · exact ⟨⟨false, rfl⟩, rfl⟩
  · exact ⟨⟨false, [c], ⟨by simp, by simp [hd], by simpa using h0⟩, rfl, rfl⟩, rfl⟩


private theorem lowerHex_spec {c : Char} {h : Nat} (hh : lowerHex? c = some h) : h < 16 ∧ hexChar h = c := by
  unfold lowerHex? at hh
  split at hh
  · rename_i hc
    cases hh
    have h1 : 48 ≤ c.toNat := hc.1
    have h2 : c.toNat ≤ 57 := hc.2
    refine ⟨by omega, ?_⟩
    simp only [hexChar, show c.toNat - 48 < 10 by omega, ite_true, show 48 + (c.toNat - 48) = c.toNat by omega,
      Char.ofNat_toNat]
  · split at hh
    · rename_i _ hc
      cases hh
      have h1 : 97 ≤ c.toNat := hc.1
      have h2 : c.toNat ≤ 102 := hc.2
      refine ⟨by omega, ?_⟩
      simp only [hexChar, show ¬ c.toNat - 87 < 10 by omega, ite_false,
        show 87 + (c.toNat - 87) = c.toNat by omega, Char.ofNat_toNat]
    · cases hh

private theorem uAny_spec {lo hi : Nat} (h : uAny lo hi = true) : ∃ x, lo ≤ x ∧ x ≤ hi ∧ uCode x = true := by
  simp only [uAny, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc] at h
  rcases h with h | h | h | h | h | h
  · exact ⟨lo, Nat.le_refl _, h.2, by simp [uCode]; omega⟩
  · exact ⟨11, h.1, h.2, rfl⟩
  · by_cases hl : lo ≤ 14
    · exact ⟨14, hl, h.2.1, rfl⟩
    · exact ⟨lo, Nat.le_refl _, h.2.2, by simp [uCode]; omega⟩
  · by_cases hl : lo ≤ 127
    · exact ⟨127, hl, h.2.1, rfl⟩
    · exact ⟨lo, Nat.le_refl _, h.2.2, by simp [uCode]; omega⟩
  · exact ⟨0x2028, h.1, h.2, rfl⟩
  · exact ⟨0x2029, h.1, h.2, rfl⟩

private theorem canonicalChar_step {held held' : String} {e e' : Escape} {o o' K : Order} {c : Char}
    (hs : canonicalChar held e o c = some (held', e', o')) (hK : orun K held.toList = some o) (he : EscOk e o) :
    escText held'.toList ++ escPart e' = escText held.toList ++ escPart e ++ [c] ∧
      orun K held'.toList = some o' ∧ EscOk e' o' := by
  have add : ∀ {d : Char} {o₁ : Order}, o.next d = some o₁ → orun K (held.push d).toList = some o₁ := fun hd => by
    rw [String.toList_push, orun_snoc, hK, Option.bind_some, hd]
  cases e with
  | none =>
    simp only [canonicalChar] at hs
    by_cases hb : c = '\\'
    · subst hb
      rw [ite_eq_left rfl] at hs
      split at hs
      · rename_i hf
        cases hs
        exact ⟨by simp [escPart], hK, hf⟩
      · cases hs
    · rw [ite_eq_right hb] at hs
      split at hs
      · rename_i hr
        cases hn : o.next c with
        | none => rw [hn] at hs; cases hs
        | some o₁ =>
          rw [hn] at hs
          cases hs
          exact ⟨by simp [escPart, escText_append, escText_cons, escText_nil, raw_escape hr], add hn, trivial⟩
      · cases hs
  | backslash =>
    simp only [canonicalChar] at hs
    by_cases hu : c = 'u'
    · subst hu
      rw [ite_eq_left rfl] at hs
      cases hs
      exact ⟨by simp [escPart, hexDigits], hK, by decide, 0x2029, rfl, he, rfl⟩
    · rw [ite_eq_right hu] at hs
      cases hx : short? c with
      | none => rw [hx] at hs; cases hs
      | some d =>
        rw [hx] at hs
        simp only at hs
        cases hn : o.next d with
        | none => rw [hn] at hs; cases hs
        | some o₁ =>
          rw [hn] at hs
          cases hs
          exact ⟨by simp [escPart, escText_append, escText_cons, escText_nil, short_escape hx], add hn, trivial⟩
  | unicode n code =>
    simp only [canonicalChar] at hs
    cases hx : lowerHex? c with
    | none => rw [hx] at hs; cases hs
    | some h =>
      rw [hx] at hs
      simp only at hs
      obtain ⟨hh, hc⟩ := lowerHex_spec hx
      have hd : hexDigits (n + 1) (code * 16 + h) = hexDigits n code ++ [c] := by
        simp only [hexDigits]
        rw [show (code * 16 + h) / 16 = code by omega, show (code * 16 + h) % 16 = h by omega, hc]
      by_cases h3 : n = 3
      · subst h3
        rw [ite_eq_left rfl] at hs
        split at hs
        · rename_i hu
          cases hn : o.next (Char.ofNat (code * 16 + h)) with
          | none => rw [hn] at hs; cases hs
          | some o₁ =>
            rw [hn] at hs
            cases hs
            refine ⟨?_, add hn, trivial⟩
            simp [escPart, escText_append, escText_cons, escText_nil, uCode_escape hu, hd]
        · cases hs
      · rw [ite_eq_right h3] at hs
        split at hs
        · rename_i hu
          simp only [hexUnit_eq] at hu
          cases hs
          obtain ⟨x, hx1, hx2, hxu⟩ := uAny_spec hu
          have hp : 0 < 16 ^ (3 - n) := Nat.pow_pos (by decide)
          refine ⟨by simp [escPart, hd], hK,
            ⟨by have := he.1; omega, x, hxu, Nat.le_trans (Nat.le_max_right _ _) hx1, ?_⟩⟩
          rw [show 4 - (n + 1) = 3 - n by omega]
          apply Nat.div_eq_of_lt_le (Nat.le_trans (Nat.le_max_left _ _) hx1)
          have : 0 < (code * 16 + h + 1) * 16 ^ (3 - n) := Nat.mul_pos (by omega) hp
          omega
        · cases hs
  | high _ => simp [canonicalChar] at hs
  | highBackslash _ => simp [canonicalChar] at hs
  | low _ _ _ => simp [canonicalChar] at hs

private theorem above_of_orun {ms : List (String × Value)} {keys : Std.TreeSet String compare} {pk : String}
    {fs : List Frame} {l : List Char} (hK : orun (keyOrder .canonical (.table ms keys pk :: fs)) l = some .free) :
    Fresh .canonical ms (String.ofList l) := by
  intro m hm
  cases ms with
  | nil => cases hm
  | cons m' ms =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hm
    subst hm
    obtain ⟨k, x⟩ := m'
    simp only [keyOrder_eq] at hK
    rcases orun_spec hK with ⟨-, hlt⟩ | ⟨r, hr, -⟩
    · exact String.toList_lt_toList_iff.mp (by rwa [String.toList_ofList])
    · cases hr

private def StrPre : Spelling → Order → List Char → String → Escape → Order → Prop
  | .any, _, tok, held, e, o => AnyStrPre tok held e ∧ o = .free
  | .canonical, K, tok, held, e, o =>
    tok = escText held.toList ++ escPart e ∧ orun K held.toList = some o ∧ EscOk e o

private theorem strPre_start {sp : Spelling} {K : Order} (hK : sp = .any → K = .free) : StrPre sp K [] "" .none K := by
  cases sp with
  | any => exact ⟨by simpa [AnyStrPre] using Chars.nil, hK rfl⟩
  | canonical => exact ⟨by simp [escText, escPart], by simp [orun], trivial⟩

private theorem strPre_step {sp : Spelling} {K o o' : Order} {tok : List Char} {held held' : String} {e e' : Escape} {c : Char}
    (h : StrPre sp K tok held e o) (hq : e = .none → c ≠ '"') (hs : strChar sp held e o c = some (held', e', o')) :
    StrPre sp K (tok ++ [c]) held' e' o' := by
  cases sp with
  | any =>
    obtain ⟨hp, rfl⟩ := h
    simp only [strChar, Option.map_eq_some_iff] at hs
    obtain ⟨⟨h₁, e₁⟩, hs₁, he₁⟩ := hs
    simp only [Prod.mk.injEq] at he₁
    obtain ⟨rfl, rfl, rfl⟩ := he₁
    exact ⟨anyStrPre_step hp hq hs₁, rfl⟩
  | canonical =>
    obtain ⟨rfl, hK, he⟩ := h
    obtain ⟨ht, hK', he'⟩ := canonicalChar_step hs hK he
    exact ⟨by rw [ht], hK', he'⟩

private theorem str_close {sp : Spelling} {K o : Order} {tok : List Char} {held : String} (h : StrPre sp K tok held .none o) :
    Str sp ('"' :: tok ++ ['"']) held := by
  cases sp with
  | any => exact ⟨tok, held.toList, rfl, h.1, String.ofList_toList.symm⟩
  | canonical =>
    obtain ⟨rfl, -, -⟩ := h
    show _ = (stringText _).toList
    rw [stringText_toList]
    simp [escPart]

private theorem key_close {sp : Spelling} {ms : List (String × Value)} {keys keys' : Std.TreeSet String compare}
    {pk : String} {fs : List Frame} {tok : List Char} {held : String} {o : Order}
    (h : StrPre sp (keyOrder sp (.table ms keys pk :: fs)) tok held .none o) (ho : o.closes = true)
    (hk : KeyMem sp keys (ms.map (·.1))) (ha : addKey sp keys held = some keys') :
    Fresh sp ms held ∧ KeyMem sp keys' (held :: ms.map (·.1)) := by
  cases sp with
  | any =>
    simp only [addKey] at ha
    split at ha
    · cases ha
    · rename_i hc
      cases ha
      exact ⟨fun hm => hc ((hk _).mpr hm), keyMem_insert hk _⟩
  | canonical =>
    obtain ⟨-, hK, -⟩ := h
    cases o with
    | pre _ => simp [Order.closes] at ho
    | free => exact ⟨by simpa using above_of_orun hK, trivial⟩

private def NumPre : Spelling → List Char → Numeral → Prop
  | .any, tok, .any n => AnyNumPre tok n
  | .canonical, tok, .canonical n => tok = n.token.reverse ∧ NumOk n
  | _, _, _ => False

private theorem numStart_canonical (c : Char) : numStart .canonical c = (figStart c).map .canonical := by
  by_cases h1 : c = '-'
  · simp [numStart, figStart, h1]
  by_cases h2 : c = '0'
  · simp [numStart, figStart, h2]
  by_cases h3 : c.isDigit = true
  · simp [numStart, figStart, h1, h2, h3]
  · simp [numStart, figStart, h1, h2, h3]

private theorem numPre_start {sp : Spelling} {c : Char} {n : Numeral} (h : numStart sp c = some n) :
    NumPre sp [c] n := by
  cases sp with
  | any =>
    simp only [numStart] at h
    split at h
    · rename_i hc
      cases h
      subst hc
      exact ⟨[], by simp, rfl, rfl, rfl, rfl, rfl⟩
    · split at h
      · rename_i _ hc
        cases h
        subst hc
        exact ⟨['0'], by simp, rfl, rfl, rfl, rfl, rfl⟩
      · split at h
        · rename_i _ h8 h9
          cases h
          exact ⟨[c], by simp, rfl, whole_single h9, by simpa using h8, rfl, rfl, rfl⟩
        · cases h
  | canonical =>
    rw [numStart_canonical] at h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hok, ht⟩ := figStart_ok hm
    exact ⟨ht.symm, hok⟩

private theorem numPre_step {sp : Spelling} {tok : List Char} {n n' : Numeral} {c : Char} (h : NumPre sp tok n)
    (hs : n.step c = some n') : NumPre sp (tok ++ [c]) n' := by
  match sp, n, h with
  | .any, .any n, h =>
    simp only [Numeral.step, Option.map_eq_some_iff] at hs
    obtain ⟨m, hm, rfl⟩ := hs
    exact anyNumPre_step h hm
  | .canonical, .canonical n, h =>
    obtain ⟨rfl, hok⟩ := h
    simp only [Numeral.step, Option.map_eq_some_iff] at hs
    obtain ⟨m, hm, rfl⟩ := hs
    exact ⟨by rw [step_token hm]; simp, numOk_step hm hok⟩
  | .any, .canonical _, h => exact (h : False).elim
  | .canonical, .any _, h => exact (h : False).elim

private theorem numPre_value {sp : Spelling} {tok : List Char} {n : Numeral} {v : Value} (h : NumPre sp tok n)
    (hv : n.value? = some v) : Number sp tok v := by
  match sp, n, h with
  | .any, .any n, h =>
    simp only [Numeral.value?] at hv
    split at hv
    · rename_i hc
      cases hv
      exact anyNumPre_number h hc
    · cases hv
  | .canonical, .canonical n, h =>
    obtain ⟨rfl, hok⟩ := h
    exact figure_number hok hv
  | .any, .canonical _, h => exact (h : False).elim
  | .canonical, .any _, h => exact (h : False).elim

private theorem depth_number {sp : Spelling} {cs : List Char} {v : Value} (h : Number sp cs v) : v.depth = 0 := by
  cases sp with
  | any =>
    obtain ⟨_, _, _, _, _, _, -, -, -, -, rfl⟩ := h
    unfold numberOf
    split <;> rfl
  | canonical =>
    obtain ⟨⟨z, rfl⟩ | ⟨d, rfl⟩, -⟩ := h <;> rfl

private def ItemPos (sp : Spelling) (items : List Value) (t : List Char) : Prop :=
  (items = [] ∧ ∃ a, t = '[' :: a ∧ Gap sp a) ∨
    ∃ a es b c, t = '[' :: a ++ es ++ b ++ ',' :: c ∧ Gap sp a ∧ Elements sp es items.reverse ∧ Gap sp b ∧ Gap sp c

private def ItemsAfter (sp : Spelling) (items : List Value) (t : List Char) : Prop :=
  ∃ a es b, t = '[' :: a ++ es ++ b ∧ Gap sp a ∧ Elements sp es items.reverse ∧ Gap sp b

private def KeyPos (sp : Spelling) (ms : List (String × Value)) (t : List Char) : Prop :=
  (ms = [] ∧ ∃ a, t = '{' :: a ∧ Gap sp a) ∨
    ∃ a mt b c, t = '{' :: a ++ mt ++ b ++ ',' :: c ∧ Gap sp a ∧ Members sp mt ms.reverse ∧ Gap sp b ∧ Gap sp c

private def ColonPos (sp : Spelling) (ms : List (String × Value)) (key : String) (t : List Char) : Prop :=
  ∃ t₀ k b, t = t₀ ++ k ++ b ∧ KeyPos sp ms t₀ ∧ Str sp k key ∧ Gap sp b

private def MemberPos (sp : Spelling) (ms : List (String × Value)) (key : String) (t : List Char) : Prop :=
  ∃ t₀ c, t = t₀ ++ ':' :: c ∧ ColonPos sp ms key t₀ ∧ Gap sp c

private def MembersAfter (sp : Spelling) (ms : List (String × Value)) (t : List Char) : Prop :=
  ∃ a mt b, t = '{' :: a ++ mt ++ b ∧ Gap sp a ∧ Members sp mt ms.reverse ∧ Gap sp b

private def ItemsOk (budget n : Nat) (items : List Value) : Prop := ∀ x ∈ items, x.depth + n + 1 ≤ budget

private def MembersOk (sp : Spelling) (budget n : Nat) (ms : List (String × Value)) : Prop :=
  (∀ x ∈ ms, x.2.depth + n + 1 ≤ budget) ∧ Keyed sp (ms.reverse.map (·.1))

private def Outer (sp : Spelling) (budget : Nat) : List Frame → Option Value → List Char → Prop
  | [], r, t => r = none ∧ Gap sp t
  | .array items :: fs, r, t => ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Outer sp budget fs r t₁ ∧ ItemsOk budget fs.length items ∧
      ItemPos sp items t₂
  | .table ms keys key :: fs, r, t => ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Outer sp budget fs r t₁ ∧
      MembersOk sp budget fs.length ms ∧ Fresh sp ms key ∧ KeyMem sp keys (key :: ms.map (·.1)) ∧ MemberPos sp ms key t₂

private def Inv (cs : List Char) (st : State) : Prop :=
  match st.mode, st.frames with
  | .value, fs => Outer st.spelling (st.budget + fs.length) fs st.result cs
  | .literal w k, fs => ∃ pre, cs = pre ++ w.chars.take k ∧ 0 < k ∧ k < w.chars.length ∧
      Outer st.spelling (st.budget + fs.length) fs st.result pre
  | .number n, fs => ∃ pre tok, cs = pre ++ tok ∧ Outer st.spelling (st.budget + fs.length) fs st.result pre ∧
      NumPre st.spelling tok n
  | .string false held e o, fs => ∃ pre tok, cs = pre ++ '"' :: tok ∧
      Outer st.spelling (st.budget + fs.length) fs st.result pre ∧ StrPre st.spelling .free tok held e o
  | .string true held e o, .table ms keys pk :: fs => ∃ pre t₀ tok, cs = pre ++ t₀ ++ '"' :: tok ∧
      Outer st.spelling (st.budget + fs.length + 1) fs st.result pre ∧
      MembersOk st.spelling (st.budget + fs.length + 1) fs.length ms ∧ KeyMem st.spelling keys (ms.map (·.1)) ∧
      KeyPos st.spelling ms t₀ ∧ StrPre st.spelling (keyOrder st.spelling (.table ms keys pk :: fs)) tok held e o
  | .key, .table ms keys _ :: fs => ∃ pre t₀, cs = pre ++ t₀ ∧
      Outer st.spelling (st.budget + fs.length + 1) fs st.result pre ∧
      MembersOk st.spelling (st.budget + fs.length + 1) fs.length ms ∧ KeyMem st.spelling keys (ms.map (·.1)) ∧
      KeyPos st.spelling ms t₀
  | .colon, .table ms keys key :: fs => ∃ pre t₀, cs = pre ++ t₀ ∧
      Outer st.spelling (st.budget + fs.length + 1) fs st.result pre ∧
      MembersOk st.spelling (st.budget + fs.length + 1) fs.length ms ∧ Fresh st.spelling ms key ∧
      KeyMem st.spelling keys (key :: ms.map (·.1)) ∧ ColonPos st.spelling ms key t₀
  | .after, [] => ∃ a vt v b, cs = a ++ vt ++ b ∧ st.result = some v ∧ Gap st.spelling a ∧ Val st.spelling vt v ∧
      Gap st.spelling b ∧ v.depth ≤ st.budget
  | .after, .array items :: fs => ∃ pre t₀, cs = pre ++ t₀ ∧
      Outer st.spelling (st.budget + fs.length + 1) fs st.result pre ∧
      ItemsOk (st.budget + fs.length + 1) fs.length items ∧ ItemsAfter st.spelling items t₀
  | .after, .table ms keys _ :: fs => ∃ pre t₀, cs = pre ++ t₀ ∧
      Outer st.spelling (st.budget + fs.length + 1) fs st.result pre ∧
      MembersOk st.spelling (st.budget + fs.length + 1) fs.length ms ∧ KeyMem st.spelling keys (ms.map (·.1)) ∧
      MembersAfter st.spelling ms t₀
  | _, _ => False

private theorem outer_cast {sp : Spelling} {B B' : Nat} {fs : List Frame} {r : Option Value} {t : List Char}
    (h : Outer sp B fs r t) (e : B = B') : Outer sp B' fs r t := e ▸ h

private theorem elements_snoc {sp : Spelling} : ∀ {es : List Char} {xs : List Value}, Elements sp es xs →
    ∀ {b c vt : List Char} {v : Value},
    Gap sp b → Gap sp c → Val sp vt v → Elements sp (es ++ b ++ ',' :: c ++ vt) (xs ++ [v])
  | _, _, .last hx, _, _, _, _, hb, hc, hv => .cons hx hb hc (.last hv)
  | _, _, .cons (cs := cs) (a := a) (b := b') (rest := rest) hx ha hb' hr, b, c, vt, v, hb, hc, hv => by
    have := Elements.cons hx ha hb' (elements_snoc hr hb hc hv)
    simpa [List.append_assoc] using this

private theorem members_snoc {sp : Spelling} : ∀ {mt : List Char} {ms : List (String × Value)}, Members sp mt ms →
    ∀ {c d k a b vt : List Char} {key : String} {v : Value}, Gap sp c → Gap sp d → Str sp k key → Gap sp a →
      Gap sp b → Val sp vt v → Members sp (mt ++ c ++ ',' :: d ++ k ++ a ++ ':' :: b ++ vt) (ms ++ [(key, v)])
  | _, _, .last hk' ha' hb' hv', _, _, _, _, _, _, _, _, hc, hd, hk, ha, hb, hv => by
    have := Members.cons hk' ha' hb' hv' hc hd (.last hk ha hb hv)
    simpa [List.append_assoc] using this
  | _, _, .cons hk' ha' hb' hv' hc' hd' hr, _, _, _, _, _, _, _, _, hc, hd, hk, ha, hb, hv => by
    have := Members.cons hk' ha' hb' hv' hc' hd' (members_snoc hr hc hd hk ha hb hv)
    simpa [List.append_assoc] using this

private theorem elements_ne_nil {sp : Spelling} {es : List Char} {xs : List Value} (h : Elements sp es xs) :
    xs ≠ [] := by
  cases h <;> simp

private theorem members_ne_nil {sp : Spelling} {mt : List Char} {ms : List (String × Value)}
    (h : Members sp mt ms) : ms ≠ [] := by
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

private theorem keyed_cons {sp : Spelling} {ms : List (String × Value)} {key : String} (v : Value)
    (h : Keyed sp (ms.reverse.map (·.1))) (hf : Fresh sp ms key) :
    Keyed sp (((key, v) :: ms).reverse.map (·.1)) := by
  cases sp with
  | any =>
    simp only [Keyed, List.reverse_cons, List.map_append, List.map_reverse, List.map_cons, List.map_nil] at h ⊢
    rw [List.nodup_append]
    refine ⟨h, by simp, fun a ha b hb e => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb e
    exact hf (List.mem_reverse.mp ha)
  | canonical =>
    simp only [Keyed, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.pairwise_append,
      List.pairwise_singleton, List.mem_singleton, forall_eq, true_and] at h ⊢
    refine ⟨h, fun a ha => ?_⟩
    cases ms with
    | nil => simp at ha
    | cons m rest =>
      have hm : m.1 < key := hf m rfl
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.pairwise_append,
        List.pairwise_singleton, List.mem_singleton, forall_eq, true_and, List.mem_append] at h ha
      rcases ha with ha | rfl
      · exact Std.lt_trans (h.2 a ha) hm
      · exact hm

private theorem itemPos_gap {sp : Spelling} {items : List Value} {t : List Char} (h : ItemPos sp items t) {c : Char}
    (hc : gap sp c = true) : ItemPos sp items (t ++ [c]) := by
  rcases h with ⟨rfl, a, rfl, ha⟩ | ⟨a, es, b, c', rfl, ha, he, hb, hc'⟩
  · exact Or.inl ⟨rfl, a ++ [c], by simp, gap_snoc ha hc⟩
  · exact Or.inr ⟨a, es, b, c' ++ [c], by simp, ha, he, hb, gap_snoc hc' hc⟩

private theorem keyPos_gap {sp : Spelling} {ms : List (String × Value)} {t : List Char} (h : KeyPos sp ms t)
    {c : Char} (hc : gap sp c = true) : KeyPos sp ms (t ++ [c]) := by
  rcases h with ⟨rfl, a, rfl, ha⟩ | ⟨a, mt, b, c', rfl, ha, hm, hb, hc'⟩
  · exact Or.inl ⟨rfl, a ++ [c], by simp, gap_snoc ha hc⟩
  · exact Or.inr ⟨a, mt, b, c' ++ [c], by simp, ha, hm, hb, gap_snoc hc' hc⟩

private theorem memberPos_gap {sp : Spelling} {ms : List (String × Value)} {key : String} {t : List Char}
    (h : MemberPos sp ms key t) {c : Char} (hc : gap sp c = true) : MemberPos sp ms key (t ++ [c]) := by
  obtain ⟨t₀, c', rfl, hcol, hc'⟩ := h
  exact ⟨t₀, c' ++ [c], by simp, hcol, gap_snoc hc' hc⟩

private theorem outer_gap {sp : Spelling} {b : Nat} {fs : List Frame} {r : Option Value} {t : List Char}
    (h : Outer sp b fs r t) {c : Char} (hc : gap sp c = true) : Outer sp b fs r (t ++ [c]) := by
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

private theorem deliver_inv {sp : Spelling} {b : Nat} {fs : List Frame} {r : Option Value} {pre : List Char}
    (h : Outer sp (b + fs.length) fs r pre) {vt : List Char} {v : Value} (hv : Val sp vt v) (hd : v.depth ≤ b)
    (m : Mode) : Inv (pre ++ vt) (deliver ⟨sp, b, fs, r, m⟩ v) := by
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
      · exact ⟨a, k ++ b' ++ ':' :: c ++ vt, [], by simp, ha, by simpa using Members.last hks hb' hc hv, gap_nil⟩
      · exact ⟨a, mt ++ b'' ++ ',' :: c'' ++ k ++ b' ++ ':' :: c ++ vt, [], by simp, ha,
          by simpa using members_snoc hm hb'' hc'' hks hb' hc hv, gap_nil⟩

private theorem deliver_inv' {sp : Spelling} {b : Nat} {fs : List Frame} {r : Option Value} {pre t : List Char}
    (h : Outer sp (b + fs.length) fs r pre) {v : Value} (hv : Val sp t v) (hd : v.depth ≤ b) (m : Mode)
    {cs : List Char} (hcs : cs = pre ++ t) : Inv cs (deliver ⟨sp, b, fs, r, m⟩ v) := by
  subst hcs
  exact deliver_inv h hv hd m

private theorem inv_after_gap {sp : Spelling} {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value}
    {c : Char} (h : Inv cs ⟨sp, b, fs, r, .after⟩) (hc : gap sp c = true) : Inv (cs ++ [c]) ⟨sp, b, fs, r, .after⟩ := by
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

private theorem inv_after_comma_array {sp : Spelling} {cs : List Char} {b : Nat} {items : List Value}
    {fs : List Frame} {r : Option Value} (h : Inv cs ⟨sp, b, .array items :: fs, r, .after⟩) :
    Inv (cs ++ [',']) ⟨sp, b, .array items :: fs, r, .value⟩ := by
  obtain ⟨pre, t₀, rfl, ho, hok, a, es, b', rfl, ha, he, hb'⟩ := h
  exact ⟨pre, '[' :: a ++ es ++ b' ++ [','], by simp, ho, hok, Or.inr ⟨a, es, b', [], rfl, ha, he, hb', gap_nil⟩⟩

private theorem inv_after_comma_table {sp : Spelling} {cs : List Char} {b : Nat} {ms : List (String × Value)}
    {keys : Std.TreeSet String compare} {key : String} {fs : List Frame} {r : Option Value}
    (h : Inv cs ⟨sp, b, .table ms keys key :: fs, r, .after⟩) :
    Inv (cs ++ [',']) ⟨sp, b, .table ms keys key :: fs, r, .key⟩ := by
  obtain ⟨pre, t₀, rfl, ho, hok, hk, a, mt, b', rfl, ha, hm, hb'⟩ := h
  exact ⟨pre, '{' :: a ++ mt ++ b' ++ [','], by simp, ho, hok, hk, Or.inr ⟨a, mt, b', [], rfl, ha, hm, hb', gap_nil⟩⟩

private theorem inv_close_array {sp : Spelling} {cs : List Char} {b : Nat} {items : List Value} {fs : List Frame}
    {r : Option Value} (h : Inv cs ⟨sp, b, .array items :: fs, r, .after⟩) (m : Mode) :
    Inv (cs ++ [']']) (deliver ⟨sp, b + 1, fs, r, m⟩ (.array items.reverse.toArray)) := by
  dsimp only [Inv] at h
  obtain ⟨pre, t₀, rfl, ho, hok, a, es, b', rfl, ha, he, hb'⟩ := h
  refine deliver_inv' (by rwa [Nat.add_right_comm]) (Val.array ha he hb') ?_ m (by simp)
  rw [depth_array]
  have := itemsDepth_le (m := fs.length + 1) (b := b + fs.length + 1) (by omega) (l := items.reverse)
    (fun x hx => by have := hok x (List.mem_reverse.mp hx); omega)
  simp
  omega

private theorem inv_close_table {sp : Spelling} {cs : List Char} {b : Nat} {ms : List (String × Value)}
    {keys : Std.TreeSet String compare} {key : String} {fs : List Frame} {r : Option Value}
    (h : Inv cs ⟨sp, b, .table ms keys key :: fs, r, .after⟩) (m : Mode) :
    Inv (cs ++ ['}']) (deliver ⟨sp, b + 1, fs, r, m⟩ (.table (arrange sp ms.reverse).toArray)) := by
  dsimp only [Inv] at h
  obtain ⟨pre, t₀, rfl, ho, ⟨hdep, hnd⟩, hk, a, mt, b', rfl, ha, hm, hb'⟩ := h
  refine deliver_inv' (by rwa [Nat.add_right_comm]) (Val.table ha hm hb' (ordered_arrange hnd)) ?_ m (by simp)
  rw [depth_table]
  have := membersDepth_le (m := fs.length + 1) (b := b + fs.length + 1) (by omega) (l := arrange sp ms.reverse)
    (fun x hx => by
      have := hdep x (List.mem_reverse.mp ((perm_arrange sp _).subset hx))
      omega)
  simp
  omega

private theorem after_inv {sp : Spelling} {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char}
    {st' : State} (h : Inv cs ⟨sp, b, fs, r, .after⟩) (hs : stepAfter ⟨sp, b, fs, r, .after⟩ c = some st') :
    Inv (cs ++ [c]) st' := by
  by_cases hc : gap sp c = true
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

private theorem val_word {sp : Spelling} (w : Word) : Val sp w.chars w.value := by
  cases w
  · exact .null
  · exact .true
  · exact .false

private theorem depth_word (w : Word) : w.value.depth = 0 := by cases w <;> rfl

private theorem itemsOk_nil {b n : Nat} : ItemsOk b n [] := fun _ hx => by cases hx

private theorem membersOk_nil {sp : Spelling} {b n : Nat} : MembersOk sp b n [] := by
  refine ⟨by simp, ?_⟩
  cases sp
  · exact List.Pairwise.nil
  · exact List.nodup_nil

private theorem literal_inv {sp : Spelling} {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {w : Word}
    {k : Nat} {c : Char} {st' : State} (h : Inv cs ⟨sp, b, fs, r, .literal w k⟩)
    (hs : stepLiteral ⟨sp, b, fs, r, .literal w k⟩ w k c = some st') : Inv (cs ++ [c]) st' := by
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

private theorem value_inv {sp : Spelling} {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char}
    {st' : State} (h : Outer sp (b + fs.length) fs r cs) (hs : stepValue ⟨sp, b, fs, r, .value⟩ c = some st') :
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
        exact ⟨cs, [], rfl, h, strPre_start fun _ => rfl⟩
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
        exact ⟨cs, ['{'], rfl, outer_cast h (by simp only; omega), membersOk_nil, keyMem_empty sp,
          Or.inl ⟨rfl, [], rfl, gap_nil⟩⟩
      simp only [h1, h2, h3, h4, h5, h6, ite_false, Option.map_eq_some_iff] at hs
      obtain ⟨n, hn, rfl⟩ := hs
      exact ⟨cs, [c], rfl, h, numPre_start hn⟩

private theorem key_inv {sp : Spelling} {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char}
    {st' : State} (h : Inv cs ⟨sp, b, fs, r, .key⟩) (hs : stepKey ⟨sp, b, fs, r, .key⟩ c = some st') :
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
        exact ⟨pre, t₀, [], by simp, ho, hok, hk, hkp, strPre_start fun e => by subst e; rw [keyOrder_eq]⟩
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
            · have e : (Value.table (arrange sp ([] : List (String × Value)).reverse).toArray) = .table #[] := by
                simp [arrange_nil]
              rw [e]
              exact deliver_inv' (outer_cast ho (by dsimp only; omega)) (Val.emptyTable ha)
                (by rw [depth_table]; simp [membersDepth]) _ (by simp)
            · exact absurd rfl (members_ne_nil hm)
          · cases hs
        · cases hs

private theorem colon_inv {sp : Spelling} {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char}
    {st' : State} (h : Inv cs ⟨sp, b, fs, r, .colon⟩) (hs : stepColon ⟨sp, b, fs, r, .colon⟩ c = some st') :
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

private theorem string_inv {sp : Spelling} {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value}
    {key : Bool} {held : String} {e : Escape} {o : Order} {c : Char} {st' : State}
    (h : Inv cs ⟨sp, b, fs, r, .string key held e o⟩)
    (hs : stepString ⟨sp, b, fs, r, .string key held e o⟩ key held e o c = some st') : Inv (cs ++ [c]) st' := by
  have cont : ∀ {held' : String} {e' : Escape} {o' : Order}, (e = .none → c ≠ '"') →
      strChar sp held e o c = some (held', e', o') →
      st' = ⟨sp, b, fs, r, .string key held' e' o'⟩ → Inv (cs ++ [c]) st' := by
    intro held' e' o' hq hstr hst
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
      (strChar sp held e o c).map (fun p => (⟨sp, b, fs, r, .string key p.1 p.2.1 p.2.2⟩ : State)) = some st' →
        Inv (cs ++ [c]) st' := by
    intro hq hm
    cases hstr : strChar sp held e o c with
    | none => simp [hstr] at hm
    | some p =>
      obtain ⟨h₁, e₁, o₁⟩ := p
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
          simp only [closeString, ite_true] at hs
          split at hs
          · rename_i hcl
            simp only [closeKey, Option.map_eq_some_iff] at hs
            obtain ⟨keys', ha, rfl⟩ := hs
            obtain ⟨hf, hk'⟩ := key_close hp hcl hk ha
            exact ⟨pre, t₀ ++ ('"' :: tok ++ ['"']), by simp, ho, hok, hf, hk', t₀, '"' :: tok ++ ['"'], [],
              by simp, hkp, str_close hp, gap_nil⟩
          · cases hs
    · rename_i hc
      exact viaStep (fun _ => hc) hs
  | _ => exact viaStep (fun h => by cases h) hs

private theorem after_inv' {cs : List Char} {st st' : State} {c : Char} (hm : st.mode = .after) (h : Inv cs st)
    (hs : stepAfter st c = some st') : Inv (cs ++ [c]) st' := by
  rcases st with ⟨sp, b, fs, r, m⟩
  simp only at hm
  subst hm
  exact after_inv h hs

private theorem number_inv {sp : Spelling} {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value}
    {n : Numeral} {c : Char} {st' : State} (h : Inv cs ⟨sp, b, fs, r, .number n⟩)
    (hs : stepNumber ⟨sp, b, fs, r, .number n⟩ n c = some st') : Inv (cs ++ [c]) st' := by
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
  rcases st with ⟨sp, b, fs, r, m⟩
  cases m with
  | value => exact value_inv h hs
  | key => exact key_inv h hs
  | colon => exact colon_inv h hs
  | after => exact after_inv h hs
  | literal w k => exact literal_inv h hs
  | number n => exact number_inv h hs
  | string key held e o => exact string_inv h hs

private theorem run_inv : ∀ {cs pre : List Char} {st st' : State}, Inv pre st → run st cs = some st' →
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

private theorem spelling_closeArray {st st' : State} (h : closeArray st = some st') : st'.spelling = st.spelling := by
  unfold closeArray at h
  split at h
  · cases h
    exact spelling_deliver _ _
  · cases h

private theorem spelling_closeTable {st st' : State} (h : closeTable st = some st') : st'.spelling = st.spelling := by
  unfold closeTable at h
  split at h
  · cases h
    simp
  · cases h

private theorem spelling_stepAfter {st st' : State} {c : Char} (h : stepAfter st c = some st') :
    st'.spelling = st.spelling := by
  unfold stepAfter at h
  repeat' split at h
  all_goals first | (cases h; rfl) | exact spelling_closeArray h | exact spelling_closeTable h | cases h

private theorem spelling_step {st st' : State} {c : Char} (hs : step st c = some st') : st'.spelling = st.spelling := by
  unfold step at hs
  split at hs
  · unfold stepValue at hs
    split at hs
    · cases hs; rfl
    · split at hs
      · split at hs
        · exact spelling_closeArray hs
        · cases hs
      · unfold startValue at hs
        repeat' split at hs
        all_goals first
          | (cases hs; rfl)
          | (unfold openFrame at hs; split at hs <;> (try cases hs) <;> rfl)
          | (obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.mp hs; rfl)
  · unfold stepKey at hs
    repeat' split at hs
    all_goals first | (cases hs; rfl) | exact spelling_closeTable hs | cases hs
  · unfold stepColon at hs
    repeat' split at hs
    all_goals first | (cases hs; rfl) | cases hs
  · exact spelling_stepAfter hs
  · unfold stepLiteral at hs
    repeat' split at hs
    all_goals first | (cases hs; simp) | (cases hs; rfl) | cases hs
  · unfold stepNumber at hs
    split at hs
    · obtain ⟨n', -, rfl⟩ := Option.map_eq_some_iff.mp hs
      rfl
    · cases hv : Numeral.value? _ with
      | none => rw [hv] at hs; cases hs
      | some v =>
        rw [hv, Option.bind_some] at hs
        simpa using spelling_stepAfter hs
  · unfold stepString strStep at hs
    have hn : ∀ {x : Option (String × Escape × Order)} {key : Bool},
        x.map (fun p => ({ st with mode := .string key p.1 p.2.1 p.2.2 } : State)) = some st' →
        st'.spelling = st.spelling := by
      intro x key hx
      obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      rfl
    split at hs
    · split at hs
      · unfold closeString at hs
        split at hs
        · split at hs
          · unfold closeKey at hs
            split at hs
            · obtain ⟨keys', -, rfl⟩ := Option.map_eq_some_iff.mp hs
              rfl
            · cases hs
          · cases hs
        · cases hs
          simp
      · exact hn hs
    · exact hn hs

private theorem spelling_run : ∀ {cs : List Char} {st st' : State}, run st cs = some st' →
    st'.spelling = st.spelling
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
      rw [spelling_run h, spelling_step hs]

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

private theorem bound_closeString {st st' : State} {key : Bool} {held : String} {o : Order}
    (h : closeString st key held o = some st') : Bound st' = Bound st := by
  unfold closeString at h
  split at h
  · split at h
    · unfold closeKey at h
      split at h
      · rename_i ms keys k fs hf
        obtain ⟨keys', -, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [Bound, hf]
      · cases h
    · cases h
  · cases h
    simp [Bound]

private theorem bound_stepString {st st' : State} {key : Bool} {held : String} {e : Escape} {o : Order} {c : Char}
    (h : stepString st key held e o c = some st') : Bound st' = Bound st := by
  have hn : ∀ {x : Option (String × Escape × Order)},
      x.map (fun p => ({ st with mode := .string key p.1 p.2.1 p.2.2 } : State)) = some st' → Bound st' = Bound st := by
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

private theorem bound_stepNumber {st st' : State} {n : Numeral} {c : Char} (h : stepNumber st n c = some st') :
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
  rcases st with ⟨sp, b, fs, r, m⟩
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
    Text st.spelling cs v ∧ v.depth ≤ st.budget := by
  rcases st with ⟨sp, b, fs, r, m⟩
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

private theorem inv_start (sp : Spelling) (d : Nat) : Inv [] (start sp d) := ⟨rfl, gap_nil⟩

theorem finish_run (sp : Spelling) (d : Nat) (cs : List Char) (v : Value) :
    ((run (start sp d) cs).bind finish) = some v ↔ Text sp cs v ∧ v.depth ≤ d := by
  constructor
  · intro h
    cases hr : run (start sp d) cs with
    | none => simp [hr] at h
    | some st =>
      rw [hr] at h
      have hinv : Inv cs st := by simpa using run_inv (inv_start sp d) hr
      have hf : finish st = some v := by simpa using h
      have := finish_inv hinv hf
      have hb := run_bound hr
      simp only [Bound, finish_frames hf, start, List.length_nil, Nat.add_zero] at hb
      rw [hb, spelling_run hr] at this
      exact this
  · rintro ⟨ht, hd⟩
    exact text_run ht hd

private theorem next_floor {o : Order} {c : Char} (h : floor o ≤ c.toNat) : ∃ o', o.next c = some o' := by
  cases o with
  | free => exact ⟨_, rfl⟩
  | pre rest =>
    cases rest with
    | nil => exact ⟨_, rfl⟩
    | cons d r =>
      simp only [floor] at h
      simp only [Order.next]
      by_cases hlt : d < c
      · exact ⟨_, ite_eq_left hlt⟩
      · have hn : ¬ d.toNat < c.toNat := hlt
        have he : c = d := Char.toNat_inj.mp (by omega)
        exact ⟨_, by rw [ite_eq_right hlt, ite_eq_left he]⟩

private theorem hexDigits_four (x : Nat) (hx : x < 65536) :
    hexDigits 4 x = [hexChar (x / 4096), hexChar (x / 256 % 16), hexChar (x / 16 % 16), hexChar (x % 16)] := by
  simp only [hexDigits, Nat.div_div_eq_div_mul, List.nil_append, List.cons_append]
  rw [show 16 * 16 = 256 by rfl, show 256 * 16 = 4096 by rfl, Nat.mod_eq_of_lt (show x / 4096 < 16 by omega)]

private theorem run_hex (b : Nat) (fs : List Frame) (r : Option Value) (key : Bool) (held : String)
    {o o' : Order} {x : Nat} (hu : uCode x = true) (hf : floor o ≤ x) (hn : o.next (Char.ofNat x) = some o') :
    ∀ n, n ≤ 3 → run ⟨.canonical, b, fs, r, .string key held (.unicode n (x / 16 ^ (4 - n))) o⟩
      ((hexDigits 4 x).drop n) = some ⟨.canonical, b, fs, r, .string key (held.push (Char.ofNat x)) .none o'⟩ := by
  have hlt := uCode_lt hu
  have d1 : x / 4096 < 16 := by omega
  have d2 : x / 256 % 16 < 16 := Nat.mod_lt _ (by decide)
  have d3 : x / 16 % 16 < 16 := Nat.mod_lt _ (by decide)
  have d4 : x % 16 < 16 := Nat.mod_lt _ (by decide)
  have e2 : x / 4096 * 16 + x / 256 % 16 = x / 256 := by omega
  have e3 : x / 256 * 16 + x / 16 % 16 = x / 16 := by omega
  have e4 : x / 16 * 16 + x % 16 = x := by omega
  have z0 : x / 65536 = 0 := by omega
  have u1 : uAny (max (x / 4096 * 16 ^ (3 - 0)) (floor o)) ((x / 4096 + 1) * 16 ^ (3 - 0) - 1) = true :=
    uAny_of (n := x) (by simp; omega) (by simp; omega) hu
  have u2 : uAny (max (x / 256 * 16 ^ (3 - 1)) (floor o)) ((x / 256 + 1) * 16 ^ (3 - 1) - 1) = true :=
    uAny_of (n := x) (by simp; omega) (by simp; omega) hu
  have u3 : uAny (max (x / 16 * 16 ^ (3 - 2)) (floor o)) ((x / 16 + 1) * 16 ^ (3 - 2) - 1) = true :=
    uAny_of (n := x) (by simp; omega) (by simp; omega) hu
  intro n hn3
  rw [hexDigits_four x (by omega)]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [List.drop_zero, List.drop_succ_cons, run_cons, step, stepString, strStep, strChar, canonicalChar, hexUnit_eq,
      lowerHex_hexChar d1,
      lowerHex_hexChar d2, lowerHex_hexChar d3, lowerHex_hexChar d4, ite_false, ite_true,
      show (0 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 3 by decide, Option.bind_some,
      e2, e3, e4, z0, u1, u2, u3, hu, hn, Option.map_some, run_nil, Nat.zero_mul, Nat.zero_add]

private theorem esc_complete (b : Nat) (fs : List Frame) (r : Option Value) (key : Bool) (held : String)
    {e : Escape} {o : Order} (he : EscOk e o) :
    ∃ w held' o', run ⟨.canonical, b, fs, r, .string key held e o⟩ w =
      some ⟨.canonical, b, fs, r, .string key held' .none o'⟩ := by
  cases e with
  | none => exact ⟨[], held, o, rfl⟩
  | backslash =>
    have hv : (Char.ofNat 0x2029).toNat = 0x2029 := toNat_ofNat_valid (uCode_valid rfl)
    obtain ⟨o', ho'⟩ := next_floor (c := Char.ofNat 0x2029) (by rw [hv]; exact he)
    refine ⟨'u' :: hexDigits 4 0x2029, held.push (Char.ofNat 0x2029), o', ?_⟩
    rw [run_cons]
    simp only [step, stepString, strStep, strChar, canonicalChar, ite_true, Option.map_some, Option.bind_some]
    exact run_hex b fs r key held (x := 0x2029) rfl he ho' 0 (by decide)
  | unicode n code =>
    obtain ⟨hn, x, hu, hf, hx⟩ := he
    have hv : (Char.ofNat x).toNat = x := toNat_ofNat_valid (uCode_valid hu)
    obtain ⟨o', ho'⟩ := next_floor (c := Char.ofNat x) (by rw [hv]; exact hf)
    refine ⟨(hexDigits 4 x).drop n, held.push (Char.ofNat x), o', ?_⟩
    rw [← hx]
    exact run_hex b fs r key held hu hf ho' n hn
  | high _ => exact (he : False).elim
  | highBackslash _ => exact (he : False).elim
  | low _ _ _ => exact (he : False).elim

private theorem order_complete (b : Nat) (fs : List Frame) (r : Option Value) (key : Bool) (held : String)
    (o : Order) :
    ∃ w held', run ⟨.canonical, b, fs, r, .string key held .none o⟩ w =
      some ⟨.canonical, b, fs, r, .string key held' .none .free⟩ := by
  cases o with
  | free => exact ⟨[], held, rfl⟩
  | pre p =>
    have ho : orun (.pre p) (p ++ [' ']) = some .free := by
      rw [orun_snoc, show orun (.pre p) p = some (.pre []) by simpa using orun_prefix p []]
      rfl
    exact ⟨_, _, run_escText ⟨.canonical, b, fs, r, .value⟩ rfl key (p ++ [' ']) held ho⟩


private theorem toString_lead (minus : Bool) {E : List Char} (hE : Lead E) :
    (toString (if minus then -(Rfc8259.digitsValue E : Int) else Rfc8259.digitsValue E)).toList =
      sign minus ++ E :=
  write_int minus hE

private theorem sci_exp {m : Nat} (minus : Bool) (h : (minus = false ∧ 16 ≤ m) ∨ (minus = true ∧ 5 ≤ m)) :
    16 ≤ (if minus then -(m : Int) else m) ∨ (if minus then -(m : Int) else m) ≤ -5 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · left
    simp only [Bool.false_eq_true, ite_false]
    omega
  · right
    simp only [ite_true]
    omega

private theorem lead_one {c : Char} (hc : c.isDigit = true) (h0 : c ≠ '0') : Lead [c] :=
  ⟨by simp, by simp [hc], by simpa using h0⟩

private theorem allDigits_snoc {F : List Char} (hF : ∀ c ∈ F, c.isDigit = true) {c : Char} (hc : c.isDigit = true) :
    ∀ x ∈ F ++ [c], x.isDigit = true := fun x hx => by
  rcases List.mem_append.mp hx with hx | hx
  · exact hF x hx
  · simp only [List.mem_singleton] at hx
    rw [hx]
    exact hc

private theorem canonical_num_complete {n : Figure} (hn : NumOk n) :
    ∃ w v, (nrun n w).isSome ∧ (write v).toList = n.token.reverse ++ w ∧
      ((∃ z, v = .integer z) ∨ (∃ d, v = .decimal d)) := by
  obtain ⟨neg, hn⟩ := hn
  have g0 : ('0' : Char).isDigit = true := rfl
  have g1 : ('1' : Char).isDigit = true := rfl
  have g5 : ('5' : Char).isDigit = true := rfl
  have g6 : ('6' : Char).isDigit = true := rfl
  have g9 : ('9' : Char).isDigit = true := rfl
  have h1 : Lead ['1'] := lead_one g1 (by decide)
  cases hp : n.phase <;> simp only [hp] at hn
  case minus =>
    obtain ⟨rfl, ht⟩ := hn
    exact ⟨['1'], _, by simp [nrun, Figure.step, hp, g1], (write_int true h1).trans (by rw [ht]; rfl),
      .inl ⟨_, rfl⟩⟩
  case zero =>
    exact ⟨['.', '0'], _, by simp [nrun, Figure.step, hp], (write_zero neg).trans (by rw [hn]; simp),
      .inr ⟨_, rfl⟩⟩
  case whole =>
    obtain ⟨P, hP, ht, -⟩ := hn
    exact ⟨[], _, rfl, (write_int neg hP).trans (by rw [ht, List.append_nil]), .inl ⟨_, rfl⟩⟩
  case pointZero =>
    exact ⟨['0'], _, by simp [nrun, Figure.step, hp], (write_zero neg).trans (by rw [hn]; simp),
      .inr ⟨_, rfl⟩⟩
  case point =>
    obtain ⟨P, hP, hl, ht, -⟩ := hn
    obtain ⟨v, hv, d, rfl⟩ := text_point neg hP hl
    exact ⟨['0'], .decimal d, by simp [nrun, Figure.step, hp, g0], by rw [hv, ht]; simp, .inr ⟨_, rfl⟩⟩
  case zeros =>
    obtain ⟨-, h3, ht⟩ := hn
    obtain ⟨v, hv, d, rfl⟩ := text_small neg h3 h1 (by decide)
    exact ⟨['1'], .decimal d, by simp [nrun, Figure.step, hp, g1], by rw [hv, ht], .inr ⟨_, rfl⟩⟩
  case small =>
    obtain ⟨k, D, hk, hD, ht, -⟩ := hn
    by_cases h0 : D.getLast? = some '0'
    · obtain ⟨v, hv, d, rfl⟩ := text_small neg hk (lead_append hD (F := ['1']) (by decide)) (by simp)
      exact ⟨['1'], .decimal d, by simp [nrun, Figure.step, hp, g1], by rw [hv, ht]; simp, .inr ⟨_, rfl⟩⟩
    · obtain ⟨v, hv, d, rfl⟩ := text_small neg hk hD h0
      exact ⟨[], .decimal d, rfl, by rw [hv, ht, List.append_nil], .inr ⟨_, rfl⟩⟩
  case fraction =>
    obtain ⟨P, F, hP, hl, hF, hFd, ht, -⟩ := hn
    by_cases h0 : F.getLast? = some '0'
    · obtain ⟨v, hv, d, rfl⟩ := text_frac neg hP hl (F := F ++ ['1']) (by simp) (allDigits_snoc hFd g1) (by simp)
      exact ⟨['1'], .decimal d, by simp [nrun, Figure.step, hp, g1], by rw [hv, ht]; simp, .inr ⟨_, rfl⟩⟩
    · obtain ⟨v, hv, d, rfl⟩ := text_frac neg hP hl hF hFd h0
      exact ⟨[], .decimal d, rfl, by rw [hv, ht, List.append_nil], .inr ⟨_, rfl⟩⟩
  case exponent =>
    obtain ⟨c, M, hc, hc0, hM, ht⟩ := hn
    have hE : Lead ['1', '6'] := ⟨by simp, by decide, by decide⟩
    have h16 : 16 ≤ Rfc8259.digitsValue ['1', '6'] := by
      have e := digitsValue_snoc ['1'] '6'
      have := digitsValue_pos h1
      have c6 : ('6' : Char).toNat = 54 := rfl
      simp only [List.cons_append, List.nil_append] at e
      omega
    obtain ⟨v, hv, d, rfl⟩ := text_sci neg hc hc0 hM (sci_exp false (.inl ⟨rfl, h16⟩))
    refine ⟨['1', '6'], .decimal d, by simp [nrun, Figure.step, hp, g1, g6], ?_, .inr ⟨_, rfl⟩⟩
    rw [hv, toString_lead false hE, ht]
    simp [sign]
  case expMinus =>
    obtain ⟨c, M, hc, hc0, hM, ht⟩ := hn
    have hE : Lead ['5'] := lead_one g5 (by decide)
    have h5 : 5 ≤ Rfc8259.digitsValue ['5'] := by
      have e := digitsValue_snoc [] '5'
      have c5 : ('5' : Char).toNat = 53 := rfl
      simp only [List.nil_append] at e
      omega
    obtain ⟨v, hv, d, rfl⟩ := text_sci neg hc hc0 hM (sci_exp true (.inr ⟨rfl, h5⟩))
    refine ⟨['5'], .decimal d, by simp [nrun, Figure.step, hp, g5], ?_, .inr ⟨_, rfl⟩⟩
    rw [hv, toString_lead true hE, ht]
    simp [sign]
  case power =>
    obtain ⟨c, M, E, minus, hc, hc0, hM, hE, ht⟩ := hn
    have hpos := digitsValue_pos hE
    by_cases hbig : (minus = false ∧ 16 ≤ Rfc8259.digitsValue E) ∨ (minus = true ∧ 5 ≤ Rfc8259.digitsValue E)
    · obtain ⟨v, hv, d, rfl⟩ := text_sci neg hc hc0 hM (sci_exp minus hbig)
      exact ⟨[], .decimal d, rfl, by rw [hv, toString_lead minus hE, ht, List.append_nil], .inr ⟨_, rfl⟩⟩
    · have hE9 : Lead (E ++ ['9']) := lead_append hE (by decide)
      have h9 := digitsValue_snoc E '9'
      have c9 : ('9' : Char).toNat = 57 := rfl
      have hb : (minus = false ∧ 16 ≤ Rfc8259.digitsValue (E ++ ['9'])) ∨
          (minus = true ∧ 5 ≤ Rfc8259.digitsValue (E ++ ['9'])) := by
        cases minus
        · exact .inl ⟨rfl, by omega⟩
        · exact .inr ⟨rfl, by omega⟩
      obtain ⟨v, hv, d, rfl⟩ := text_sci neg hc hc0 hM (sci_exp minus hb)
      refine ⟨['9'], .decimal d, by simp [nrun, Figure.step, hp, g9], ?_, .inr ⟨_, rfl⟩⟩
      rw [hv, toString_lead minus hE9, ht]
      simp


private def strRun (held : String) (e : Escape) (cs : List Char) : Option (String × Escape) :=
  cs.foldlM (fun p c => anyChar p.1 p.2 c) (held, e)

private theorem step_string_noquote {b : Nat} {fs : List Frame} {r : Option Value} {key : Bool} {held : String}
    {e : Escape} {o : Order} {c : Char} (hq : c ≠ '"') :
    step ⟨.any, b, fs, r, .string key held e o⟩ c =
      (anyChar held e c).map fun p => ⟨.any, b, fs, r, .string key p.1 p.2 o⟩ := by
  cases e <;> simp [step, stepString, strStep, strChar, hq, Option.map_map, Function.comp_def]

private theorem run_strRun {b : Nat} {fs : List Frame} {r : Option Value} {key : Bool} {o : Order} :
    ∀ {ext : List Char} {held : String} {e : Escape} {held' : String} {e' : Escape}, (∀ c ∈ ext, c ≠ '"') →
      strRun held e ext = some (held', e') →
        run ⟨.any, b, fs, r, .string key held e o⟩ ext = some ⟨.any, b, fs, r, .string key held' e' o⟩
  | [], held, e, held', e', _, h => by
    simp [strRun] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | c :: ext, held, e, held', e', hq, h => by
    simp only [strRun, List.foldlM_cons] at h
    cases hs : anyChar held e c with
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

private theorem strPre_close {tok : List Char} {held : String} {e : Escape} (h : AnyStrPre tok held e) :
    ∃ ext held', (∀ c ∈ ext, c ≠ '"') ∧ strRun held e ext = some (held', .none) := by
  cases e with
  | none => exact ⟨[], held, by simp, rfl⟩
  | backslash => exact ⟨['n'], _, by decide, by simp [strRun, anyChar, unescape?] <;> rfl⟩
  | unicode n code =>
    obtain ⟨t, ds, -, -, hds, hlen, hn, h2, h3⟩ := h
    have hb := hexOf_lt hds
    rw [hlen] at hb
    match n, hn, hlen, hb, h2, h3 with
    | 0, _, hlen, hb, _, _ =>
      have : code = 0 := by simp at hb; omega
      subst this
      exact ⟨['0', '0', '0', '0'], _, by decide, by simp [strRun, anyChar, hexValue?] <;> rfl⟩
    | 1, _, _, hb, _, _ =>
      simp at hb
      have k1 : ¬(220 ≤ code * 16 ∧ code * 16 ≤ 223) := by omega
      have k2 : ¬(55296 ≤ code * 16 * 16 * 16 ∧ code * 16 * 16 * 16 < 56320) := by omega
      exact ⟨['0', '0', '0'], _, by decide, by simp [strRun, anyChar, hexValue?, k1, k2] <;> rfl⟩
    | 2, _, _, hb, h2, _ =>
      simp at hb
      have k0 := h2 rfl
      by_cases hh : 55296 ≤ code * 16 * 16 ∧ code * 16 * 16 < 56320
      · exact ⟨['0', '0', '\\', 'u', 'd', 'c', '0', '0'], _, by decide,
          by simp [strRun, anyChar, hexValue?, hh] <;> rfl⟩
      · exact ⟨['0', '0'], _, by decide, by simp [strRun, anyChar, hexValue?, hh] <;> rfl⟩
    | 3, _, _, hb, _, h3 =>
      simp at hb
      have k0 := h3 rfl
      by_cases hh : 55296 ≤ code * 16 ∧ code * 16 < 56320
      · exact ⟨['0', '\\', 'u', 'd', 'c', '0', '0'], _, by decide, by simp [strRun, anyChar, hexValue?, hh] <;> rfl⟩
      · exact ⟨['0'], _, by decide, by simp [strRun, anyChar, hexValue?, hh] <;> rfl⟩
  | high h =>
    exact ⟨['\\', 'u', 'd', 'c', '0', '0'], _, by decide, by simp [strRun, anyChar, hexValue?] <;> rfl⟩
  | highBackslash h =>
    exact ⟨['u', 'd', 'c', '0', '0'], _, by decide, by simp [strRun, anyChar, hexValue?] <;> rfl⟩
  | low h n code =>
    obtain ⟨t, ds, ds', -, -, -, -, -, -, hds', hlen', hn, q1, q2, q3⟩ := h
    have hb := hexOf_lt hds'
    rw [hlen'] at hb
    match n, hn, hb, q1, q2, q3 with
    | 0, _, hb, _, _, _ =>
      have : code = 0 := by simp at hb; omega
      subst this
      exact ⟨['d', 'c', '0', '0'], _, by decide, by simp [strRun, anyChar, hexValue?] <;> rfl⟩
    | 1, _, _, q1, _, _ =>
      have := q1 rfl
      subst this
      exact ⟨['c', '0', '0'], _, by decide, by simp [strRun, anyChar, hexValue?] <;> rfl⟩
    | 2, _, _, _, _, _ =>
      exact ⟨['0', '0'], _, by decide, by simp [strRun, anyChar, hexValue?] <;> rfl⟩
    | 3, _, hb, _, _, q3 =>
      have k := q3 rfl
      exact ⟨['0'], _, by decide, by simp [strRun, anyChar, hexValue?] <;> rfl⟩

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

private theorem any_key_complete {b : Nat} {ms : List (String × Value)} {keys : Std.TreeSet String compare}
    {pk : String} {fs : List Frame} {r : Option Value} (hk : KeyMem .any keys (ms.map (·.1))) (held : String) :
    ∃ w keys' s, run ⟨.any, b, .table ms keys pk :: fs, r, .string true held .none .free⟩ w =
      some ⟨.any, b, .table ms keys' s :: fs, r, .colon⟩ := by
  obtain ⟨n, hn⟩ := exists_fresh (ms.map (·.1)) held.toList
  have he : held ++ String.ofList (List.replicate n 'a') = String.ofList (held.toList ++ List.replicate n 'a') :=
    String.toList_inj.mp (by simp)
  have hc : keys.contains (held ++ String.ofList (List.replicate n 'a')) = false := by
    cases h : keys.contains (held ++ String.ofList (List.replicate n 'a')) with
    | false => rfl
    | true =>
      have := (hk _).mp h
      rw [he] at this
      exact absurd this hn
  have h1 := run_strRun (b := b) (fs := .table ms keys pk :: fs) (r := r) (key := true) (o := .free)
    (ext := List.replicate n 'a') (fun c hc => by simp at hc; rw [hc.2]; decide) (strRun_plain n held)
  refine ⟨List.replicate n 'a' ++ ['"'], keys.insert (held ++ String.ofList (List.replicate n 'a')),
    held ++ String.ofList (List.replicate n 'a'), ?_⟩
  rw [run_append, h1]
  simp only [Option.bind_some, run_cons, step, stepString, strStep, ite_true, closeString, Order.closes, closeKey, addKey, hc,
    Bool.false_eq_true, ite_false, Option.map_some, run_nil]

private theorem canonical_key_complete {b : Nat} {ms : List (String × Value)} {keys : Std.TreeSet String compare}
    {pk : String} {fs : List Frame} {r : Option Value} {held : String} {e : Escape} {o : Order} (he : EscOk e o) :
    ∃ w keys' s, run ⟨.canonical, b, .table ms keys pk :: fs, r, .string true held e o⟩ w =
      some ⟨.canonical, b, .table ms keys' s :: fs, r, .colon⟩ := by
  obtain ⟨w, held', o', hw⟩ := esc_complete b (.table ms keys pk :: fs) r true held he
  obtain ⟨w₂, held'', hw₂⟩ := order_complete b (.table ms keys pk :: fs) r true held' o'
  refine ⟨w ++ w₂ ++ ['"'], keys, held'', ?_⟩
  rw [run_append, run_append, hw, Option.bind_some, hw₂, Option.bind_some]
  simp [run_cons, step, stepString, closeString, Order.closes, closeKey, addKey]

private theorem key_complete {sp : Spelling} {b : Nat} {ms : List (String × Value)}
    {keys : Std.TreeSet String compare} {pk : String} {fs : List Frame} {r : Option Value} {tok : List Char}
    {held : String} {e : Escape} {o : Order} (h : StrPre sp (keyOrder sp (.table ms keys pk :: fs)) tok held e o)
    (hk : KeyMem sp keys (ms.map (·.1))) :
    ∃ w keys' s, run ⟨sp, b, .table ms keys pk :: fs, r, .string true held e o⟩ w =
      some ⟨sp, b, .table ms keys' s :: fs, r, .colon⟩ := by
  cases sp with
  | any =>
    obtain ⟨hp, rfl⟩ := h
    obtain ⟨ext, held', hq, hs⟩ := strPre_close hp
    obtain ⟨w, keys', s, hw⟩ := any_key_complete (b := b) (pk := pk) (fs := fs) (r := r) hk held'
    exact ⟨ext ++ w, keys', s, by rw [run_append, run_strRun hq hs, Option.bind_some]; exact hw⟩
  | canonical =>
    obtain ⟨-, -, he⟩ := h
    exact canonical_key_complete he

private theorem str_complete {sp : Spelling} {b : Nat} {fs : List Frame} {r : Option Value} {K : Order}
    {tok : List Char} {held : String} {e : Escape} {o : Order} (h : StrPre sp K tok held e o) :
    ∃ w held' o', run ⟨sp, b, fs, r, .string false held e o⟩ w = some ⟨sp, b, fs, r, .string false held' .none o'⟩ := by
  cases sp with
  | any =>
    obtain ⟨hp, rfl⟩ := h
    obtain ⟨ext, held', hq, hs⟩ := strPre_close hp
    exact ⟨ext, held', .free, run_strRun hq hs⟩
  | canonical =>
    obtain ⟨-, -, he⟩ := h
    exact esc_complete b fs r false held he

private theorem num_zero {n : Num} (hc : canEnd n.phase = false) :
    ∃ n', n.step '0' = some n' ∧ canEnd n'.phase = true := by
  unfold Num.step
  cases hp : n.phase <;> simp [hp, canEnd] at hc ⊢

private theorem num_complete {sp : Spelling} {b : Nat} {fs : List Frame} {r : Option Value} {tok : List Char}
    {n : Numeral} (h : NumPre sp tok n) :
    ∃ w n' v, run ⟨sp, b, fs, r, .number n⟩ w = some ⟨sp, b, fs, r, .number n'⟩ ∧ n'.value? = some v := by
  match sp, n, h with
  | .any, .any n, _ =>
    cases hc : canEnd n.phase with
    | true => exact ⟨[], .any n, n.value, rfl, by simp [Numeral.value?, hc]⟩
    | false =>
      obtain ⟨n', hn', hc'⟩ := num_zero hc
      refine ⟨['0'], .any n', n'.value, ?_, by simp [Numeral.value?, hc']⟩
      rw [run_cons, step_number (n' := .any n') rfl (by simp [Numeral.step, hn']), Option.bind_some]
      rfl
  | .canonical, .canonical n, h =>
    obtain ⟨-, hok⟩ := h
    obtain ⟨w, v, hw, hv, hnum⟩ := canonical_num_complete hok
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hw
    refine ⟨w, .canonical n', v, run_nrun ⟨.canonical, b, fs, r, .value⟩ n w hn', ?_⟩
    exact value_of_write (by rw [nrun_token n w hn', List.reverse_append, List.reverse_reverse, hv]) hnum
  | .any, .canonical _, h => exact (h : False).elim
  | .canonical, .any _, h => exact (h : False).elim

private def closer : Frame → Char
  | .array _ => ']'
  | .table _ _ _ => '}'

private theorem closer_number (f : Frame) : isNumberChar (closer f) = false := by
  cases f <;> rfl

private theorem run_close : ∀ (fs : List Frame) (f : Frame) (sp : Spelling) (b : Nat) (r : Option Value),
    ∃ v, run ⟨sp, b, f :: fs, r, .after⟩ ((f :: fs).map closer) = some ⟨sp, b + fs.length + 1, [], some v, .after⟩
  | fs, f, sp, b, r => by
    have g1 : gap sp ']' = false := gap_eq_false (by decide)
    have g2 : gap sp '}' = false := gap_eq_false (by decide)
    induction fs generalizing f b r with
    | nil =>
      cases f with
      | array items =>
        exact ⟨.array items.reverse.toArray, by simp [closer, run_cons, step, stepAfter, closeArray, deliver]⟩
      | table ms keys key =>
        exact ⟨.table (arrange sp ms.reverse).toArray, by simp [closer, run_cons, step, stepAfter, closeTable,
          deliver]⟩
    | cons f' fs ih =>
      have key : ∀ v : Value, ∃ f'', closer f'' = closer f' ∧
          deliver ⟨sp, b + 1, f' :: fs, r, .after⟩ v = ⟨sp, b + 1, f'' :: fs, r, .after⟩ := by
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
        simp only [closer, step, stepAfter, g1, Bool.false_eq_true, ite_false, closeArray]
        simp only [Char.reduceEq, ite_false, ite_true]
        rw [hd, List.map_cons, ← hc, ← List.map_cons]
        exact hv
      | table ms keys k =>
        obtain ⟨f'', hc, hd⟩ := key (.table (arrange sp ms.reverse).toArray)
        obtain ⟨v, hv⟩ := ih f'' (b + 1) r
        refine ⟨v, ?_⟩
        rw [List.map_cons, run_cons, hlen]
        simp only [closer, step, stepAfter, g2, Bool.false_eq_true, ite_false, closeTable]
        simp only [Char.reduceEq, ite_false, ite_true]
        rw [hd, List.map_cons, ← hc, ← List.map_cons]
        exact hv

private theorem finish_of_after {st₁ st₂ : State} (h : flush st₁ = some st₂) (hm : st₂.mode = .after)
    (htop : st₂.frames = [] → st₂.result.isSome) : ∃ w v, (run st₁ w).bind finish = some v := by
  rcases st₂ with ⟨sp, b, fs, r, m⟩
  simp only at hm
  subst hm
  cases fs with
  | nil =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (htop rfl)
    refine ⟨[], v, ?_⟩
    simp only at hv
    simp [finish, h, done, hv]
  | cons f fs =>
    obtain ⟨v, hv⟩ := run_close fs f sp b r
    refine ⟨(f :: fs).map closer, v, ?_⟩
    rw [List.map_cons, run_flush h (closer_number f), ← List.map_cons, hv]
    simp [finish, flush, done]

private theorem top_result (st : State) (v : Value) : (deliver st v).frames = [] → (deliver st v).result.isSome := by
  rcases st with ⟨sp, b, fs, r, m⟩
  cases fs with
  | nil => intro; rfl
  | cons f fs => cases f <;> intro h <;> cases h

private theorem deliver_literal (sp : Spelling) (b : Nat) (fs : List Frame) (r : Option Value) (w : Word)
    (k : Nat) (v : Value) : deliver ⟨sp, b, fs, r, .literal w k⟩ v = deliver ⟨sp, b, fs, r, .value⟩ v := by
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

private theorem run_literal_rest (sp : Spelling) (b : Nat) (fs : List Frame) (r : Option Value) {w : Word} {k : Nat}
    (hk0 : 0 < k) (hk : k < w.chars.length) :
    run ⟨sp, b, fs, r, .literal w k⟩ (w.chars.drop k) = some (deliver ⟨sp, b, fs, r, .value⟩ w.value) := by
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

private theorem finish_colon (sp : Spelling) (b : Nat) (fs : List Frame) (r : Option Value) :
    ∃ w v, (run ⟨sp, b, fs, r, .colon⟩ w).bind finish = some v := by
  have hr : run ⟨sp, b, fs, r, .colon⟩ [':'] = some ⟨sp, b, fs, r, .value⟩ := by simp [run_cons, step, stepColon]
  exact finish_via hr (finish_via (run_word _ rfl .null) (finish_deliver _ _))

private theorem complete_inv {cs : List Char} {st : State} (h : Inv cs st) : ∃ w v,
    (run st w).bind finish = some v := by
  rcases st with ⟨sp, b, fs, r, m⟩
  cases m with
  | value => exact finish_via (run_word _ rfl .null) (finish_deliver _ _)
  | after =>
    cases fs with
    | nil =>
      obtain ⟨a, vt, v, w, -, hr, -⟩ := h
      exact finish_of_after (flush_after rfl) rfl (fun _ => by simp only at hr; simp [hr])
    | cons f fs => exact finish_of_after (flush_after rfl) rfl (fun h => by cases h)
  | colon => exact finish_colon sp b fs r
  | key =>
    match fs, h with
    | .table ms keys pk :: fs', ⟨_, _, _, _, _, hk, _⟩ =>
      have hr : run ⟨sp, b, .table ms keys pk :: fs', r, .key⟩ ['"'] =
          some ⟨sp, b, .table ms keys pk :: fs', r,
            .string true "" .none (keyOrder sp (.table ms keys pk :: fs'))⟩ := by
        simp [run_cons, step, stepKey]
      obtain ⟨w, keys', s, hw⟩ := key_complete (b := b) (r := r) (tok := [])
        (strPre_start (sp := sp) (K := keyOrder sp (.table ms keys pk :: fs')) fun e => by subst e; rw [keyOrder_eq]) hk
      exact finish_via hr (finish_via hw (finish_colon sp b _ r))
  | literal w k =>
    obtain ⟨_, _, hk0, hk, _⟩ := h
    exact finish_via (run_literal_rest sp b fs r hk0 hk) (finish_deliver _ _)
  | number n =>
    obtain ⟨pre, tok, -, -, hp⟩ := h
    obtain ⟨w, n', v, hw, hv⟩ := num_complete (b := b) (fs := fs) (r := r) hp
    have hf : flush ⟨sp, b, fs, r, .number n'⟩ = some (deliver ⟨sp, b, fs, r, .number n'⟩ v) := by
      simp [flush, hv]
    exact finish_via hw (finish_of_after hf (mode_deliver _ _) (top_result _ _))
  | string key held e o =>
    cases key with
    | false =>
      obtain ⟨pre, tok, -, -, hp⟩ := h
      obtain ⟨w, held', o', hw⟩ := str_complete (b := b) (fs := fs) (r := r) hp
      have h2 : run ⟨sp, b, fs, r, .string false held' .none o'⟩ ['"'] =
          some (deliver ⟨sp, b, fs, r, .string false held' .none o'⟩ (.string held')) := by
        simp [run_cons, step, stepString, closeString]
      exact finish_via hw (finish_via h2 (finish_deliver _ _))
    | true =>
      match fs, h with
      | .table ms keys pk :: fs', ⟨_, _, tok, _, _, _, hk, _, hp⟩ =>
        obtain ⟨w, keys', s, hw⟩ := key_complete (b := b) (r := r) hp hk
        exact finish_via hw (finish_colon sp b _ r)

theorem alive_run (sp : Spelling) (d : Nat) (cs : List Char) :
    (run (start sp d) cs).isSome ↔ ∃ rest v, Text sp (cs ++ rest) v ∧ v.depth ≤ d := by
  constructor
  · intro h
    cases hr : run (start sp d) cs with
    | none => simp [hr] at h
    | some st =>
      have hinv : Inv cs st := by simpa using run_inv (inv_start sp d) hr
      obtain ⟨w, v, hw⟩ := complete_inv hinv
      refine ⟨w, v, (finish_run sp d (cs ++ w) v).mp ?_⟩
      rw [run_append, hr]
      simpa using hw
  · rintro ⟨rest, v, ht, hd⟩
    have := text_run ht hd
    rw [run_append] at this
    cases hr : run (start sp d) cs with
    | none => simp [hr] at this
    | some st => rfl

private theorem ne_wide {c d : Char} (hc : 0x80 ≤ c.toNat) (hd : d.toNat < 0x80) : c ≠ d := by
  rintro rfl
  omega

private theorem isDigit_wide {c : Char} (hc : 0x80 ≤ c.toNat) : c.isDigit = false := by
  cases h : c.isDigit with
  | false => rfl
  | true =>
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    have : c.toNat ≤ 57 := h.2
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

private theorem lowerHex_wide {c : Char} (hc : 0x80 ≤ c.toNat) : lowerHex? c = none := by
  unfold lowerHex?
  have h1 : ¬(c ≤ '9') := fun h => by
    have : c.toNat ≤ 57 := h
    omega
  have h2 : ¬(c ≤ 'f') := fun h => by
    have : c.toNat ≤ 102 := h
    omega
  simp [h1, h2]

private theorem unescape_wide {c : Char} (hc : 0x80 ≤ c.toNat) : unescape? c = none := by
  cases h : unescape? c with
  | none => rfl
  | some d =>
    unfold unescape? at h
    split at h <;> first | (cases h; simp at hc) | cases h

private theorem short_wide {c : Char} (hc : 0x80 ≤ c.toNat) : short? c = none := by
  simp [short?, ne_wide hc (d := '"') (by decide), ne_wide hc (d := '\\') (by decide),
    ne_wide hc (d := 'b') (by decide), ne_wide hc (d := 't') (by decide), ne_wide hc (d := 'n') (by decide),
    ne_wide hc (d := 'f') (by decide), ne_wide hc (d := 'r') (by decide)]

private theorem word_narrow {w : Word} {k : Nat} {r : Char} (h : w.chars[k]? = some r) : r.toNat < 0x80 := by
  have hm := List.mem_of_getElem? h
  cases w <;> simp [Word.chars] at hm <;> rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem gap_wide {sp : Spelling} {c : Char} (hc : 0x80 ≤ c.toNat) : gap sp c = false := by
  cases h : gap sp c with
  | false => rfl
  | true => rcases gap_ws h with rfl | rfl | rfl | rfl <;> simp at hc

private theorem number_wide {c : Char} (hc : 0x80 ≤ c.toNat) : isNumberChar c = false := by
  simp [isNumberChar, isDigit_wide hc, ne_wide hc (d := '.') (by decide), ne_wide hc (d := 'e') (by decide),
    ne_wide hc (d := 'E') (by decide), ne_wide hc (d := '+') (by decide), ne_wide hc (d := '-') (by decide)]

private theorem stepAfter_wide (st : State) {c : Char} (hc : 0x80 ≤ c.toNat) : stepAfter st c = none := by
  have h1 := ne_wide (d := ',') hc (by decide)
  have h2 := ne_wide (d := ']') hc (by decide)
  have h3 := ne_wide (d := '}') hc (by decide)
  simp only [stepAfter, gap_wide hc, Bool.false_eq_true, ite_false]
  split <;> simp [h1, h2, h3]

private theorem numStart_wide {sp : Spelling} {c : Char} (hc : 0x80 ≤ c.toNat) : numStart sp c = none := by
  cases sp <;> simp [numStart, ne_wide hc (d := '-') (by decide), ne_wide hc (d := '0') (by decide), isDigit_wide hc]

private theorem step_wide_iff (st : State) {c : Char} (hc : 0x80 ≤ c.toNat) :
    (step st c).isSome = true ↔
      ∃ key held o, st.mode = .string key held .none o ∧ (strChar st.spelling held .none o c).isSome = true := by
  have ne : ∀ d : Char, d.toNat < 0x80 → c ≠ d := fun d hd => ne_wide hc hd
  rcases st with ⟨sp, b, fs, r, m⟩
  cases m with
  | value =>
    have : stepValue ⟨sp, b, fs, r, .value⟩ c = none := by
      simp [stepValue, startValue, gap_wide hc, ne ']' (by decide), ne 'n' (by decide), ne 't' (by decide),
        ne 'f' (by decide), ne '"' (by decide), ne '[' (by decide), ne '{' (by decide), numStart_wide hc]
    simp [step, this]
  | key =>
    have : stepKey ⟨sp, b, fs, r, .key⟩ c = none := by
      simp [stepKey, gap_wide hc, ne '"' (by decide), ne '}' (by decide)]
    simp [step, this]
  | colon =>
    have : stepColon ⟨sp, b, fs, r, .colon⟩ c = none := by
      simp [stepColon, gap_wide hc, ne ':' (by decide)]
    simp [step, this]
  | after => simp [step, stepAfter_wide _ hc]
  | literal w k =>
    have : stepLiteral ⟨sp, b, fs, r, .literal w k⟩ w k c = none := by
      unfold stepLiteral
      split
      · rename_i x hx
        rw [ite_eq_right (ne x (word_narrow hx))]
      · rfl
    simp [step, this]
  | number n =>
    have : stepNumber ⟨sp, b, fs, r, .number n⟩ n c = none := by
      simp only [stepNumber, number_wide hc, Bool.false_eq_true, ite_false]
      cases n.value? with
      | none => rfl
      | some v => simp [stepAfter_wide _ hc]
    simp [step, this]
  | string key held e o =>
    cases e with
    | none =>
      simp only [step, stepString, strStep, ne '"' (by decide), ite_false, Option.isSome_map]
      constructor
      · intro h
        exact ⟨key, held, o, rfl, h⟩
      · rintro ⟨_, _, _, hm, h⟩
        cases hm
        exact h
    | _ =>
      have hs : ∀ e', e' ≠ Escape.none → strChar sp held e' o c = none →
          step ⟨sp, b, fs, r, .string key held e' o⟩ c = none := by
        intro e' he' h
        cases e' <;> simp_all [step, stepString, strStep]
      rw [hs _ (by simp) (by
        cases sp <;> simp [strChar, anyChar, canonicalChar, ne 'u' (by decide), ne '\\' (by decide),
          hexValue_wide hc, lowerHex_wide hc, unescape_wide hc, short_wide hc])]
      simp

private def Allowed : Spelling → Nat → Prop
  | .any, x => (0x80 ≤ x ∧ x ≤ 0xD7FF) ∨ (0xE000 ≤ x ∧ x ≤ 0x10FFFF)
  | .canonical, x => (0xA0 ≤ x ∧ x ≤ 0x2027) ∨ (0x202A ≤ x ∧ x ≤ 0xD7FF) ∨ (0xE000 ≤ x ∧ x ≤ 0x10FFFF)

private theorem allowed_valid {sp : Spelling} {x : Nat} (h : Allowed sp x) : x.isValidChar ∧ 0x80 ≤ x := by
  have : (0x80 ≤ x ∧ x ≤ 0xD7FF) ∨ (0xE000 ≤ x ∧ x ≤ 0x10FFFF) := by
    cases sp <;> simp only [Allowed] at h <;> omega
  rcases this with h | h
  · exact ⟨Or.inl (by omega), h.1⟩
  · exact ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩

private theorem wide_spec {sp : Spelling} {a hi : Nat} (ha : 0x80 ≤ a) (h : wide sp a hi = true) :
    ∃ x, a ≤ x ∧ x ≤ hi ∧ Allowed sp x := by
  cases sp with
  | any =>
    simp only [wide, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨a, Nat.le_refl _, h.1, .inl ⟨ha, h.2⟩⟩
    · by_cases ha' : a ≤ 0xE000
      · exact ⟨0xE000, ha', h.1.2, .inr ⟨by decide, by decide⟩⟩
      · exact ⟨a, Nat.le_refl _, h.1.1, .inr ⟨by omega, h.2⟩⟩
  | canonical =>
    simp only [wide, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc] at h
    rcases h with h | h | h
    · by_cases ha' : a ≤ 0xA0
      · exact ⟨0xA0, ha', h.2.1, .inl ⟨by decide, by decide⟩⟩
      · exact ⟨a, Nat.le_refl _, h.2.2, .inl ⟨by omega, h.1⟩⟩
    · by_cases ha' : a ≤ 0x202A
      · exact ⟨0x202A, ha', h.2.1, .inr (.inl ⟨by decide, by decide⟩)⟩
      · exact ⟨a, Nat.le_refl _, h.2.2, .inr (.inl ⟨by omega, h.1⟩)⟩
    · by_cases ha' : a ≤ 0xE000
      · exact ⟨0xE000, ha', h.2.1, .inr (.inr ⟨by decide, by decide⟩)⟩
      · exact ⟨a, Nat.le_refl _, h.2.2, .inr (.inr ⟨by omega, h.1⟩)⟩

private theorem wide_of {sp : Spelling} {a hi x : Nat} (h1 : a ≤ x) (h2 : x ≤ hi) (h : Allowed sp x) :
    wide sp a hi = true := by
  cases sp <;> simp only [Allowed] at h <;> simp only [wide, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] <;>
    omega

private theorem next_isSome {o : Order} {c : Char} : (o.next c).isSome = true ↔ floor o ≤ c.toNat := by
  constructor
  · intro h
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp h
    exact floor_le ho'
  · intro h
    obtain ⟨o', ho'⟩ := next_floor h
    rw [ho']
    rfl

private theorem mustEscape_iff {c : Char} :
    mustEscape c = true ↔ c.toNat < 0x20 ∨ (0x7F ≤ c.toNat ∧ c.toNat ≤ 0x9F) ∨ c.toNat = 0x2028 ∨
      c.toNat = 0x2029 := by
  simp [mustEscape, or_assoc]

private theorem accept_wide {sp : Spelling} {held : String} {o : Order} {c : Char} (hc : 0x80 ≤ c.toNat) :
    (strChar sp held .none o c).isSome = true ↔ Allowed sp c.toNat ∧ (sp = .canonical → floor o ≤ c.toNat) := by
  have hv : c.toNat.isValidChar := c.valid
  have h2 := ne_wide (d := '\\') hc (by decide)
  cases sp with
  | any =>
    have : ¬c.toNat < 0x20 := by omega
    simp only [strChar, anyChar, h2, this, ite_false, Option.map_some, Option.isSome_some, true_iff]
    refine ⟨?_, by simp⟩
    simp only [Allowed]
    rcases hv with hv | hv <;> omega
  | canonical =>
    have h1 := ne_wide (d := '"') hc (by decide)
    have e : raw c = true ↔ Allowed .canonical c.toNat := by
      have : raw c = true ↔ ¬(c.toNat < 0x20 ∨ (0x7F ≤ c.toNat ∧ c.toNat ≤ 0x9F) ∨ c.toNat = 0x2028 ∨
          c.toNat = 0x2029) := by
        rw [← mustEscape_iff]
        simp [raw, h1, h2]
      rw [this]
      simp only [Allowed]
      rcases hv with hv | hv <;> omega
    simp only [strChar, canonicalChar, h2, ite_false, forall_const]
    cases hr : raw c with
    | false => simp [← e, hr]
    | true => simp [← e, hr, Option.isSome_map, next_isSome]

theorem stepRange_iff (st : State) {lo hi : Nat} (hlo : 0x80 ≤ lo) :
    stepRange st lo hi = true ↔ ∃ c : Char, lo ≤ c.toNat ∧ c.toNat ≤ hi ∧ (step st c).isSome = true := by
  have key : ∀ {key : Bool} {held : String} {o : Order}, st.mode = .string key held .none o →
      (stepRange st lo hi = true ↔
        ∃ x, lo ≤ x ∧ x ≤ hi ∧ Allowed st.spelling x ∧ (st.spelling = .canonical → floor o ≤ x)) := by
    intro key held o hm
    rcases st with ⟨sp, b, fs, r, m⟩
    simp only at hm
    subst hm
    cases sp with
    | any =>
      simp only [stepRange]
      constructor
      · intro h
        obtain ⟨x, h1, h2, h3⟩ := wide_spec hlo h
        exact ⟨x, h1, h2, h3, by simp⟩
      · rintro ⟨x, h1, h2, h3, -⟩
        exact wide_of h1 h2 h3
    | canonical =>
      simp only [stepRange, forall_const]
      constructor
      · intro h
        obtain ⟨x, h1, h2, h3⟩ := wide_spec (Nat.le_trans hlo (Nat.le_max_left _ _)) h
        exact ⟨x, Nat.le_trans (Nat.le_max_left _ _) h1, h2, h3, Nat.le_trans (Nat.le_max_right _ _) h1⟩
      · rintro ⟨x, h1, h2, h3, h4⟩
        exact wide_of (Nat.max_le.mpr ⟨h1, h4⟩) h2 h3
  constructor
  · intro h
    have hm : ∃ key held o, st.mode = .string key held .none o := by
      rcases st with ⟨sp, b, fs, r, m⟩
      unfold stepRange at h
      split at h
      · rename_i key held o _ hm
        exact ⟨key, held, o, hm⟩
      · rename_i key held o _ hm
        exact ⟨key, held, o, hm⟩
      · cases h
    obtain ⟨k, held, o, hm⟩ := hm
    obtain ⟨x, h1, h2, h3, h4⟩ := (key hm).mp h
    obtain ⟨hx, hx8⟩ := allowed_valid h3
    have hv := toNat_ofNat_valid hx
    refine ⟨Char.ofNat x, by rw [hv]; exact h1, by rw [hv]; exact h2, ?_⟩
    rw [step_wide_iff _ (by rw [hv]; exact hx8)]
    exact ⟨k, held, o, hm, (accept_wide (by rw [hv]; exact hx8)).mpr ⟨by rw [hv]; exact h3, by rw [hv]; exact h4⟩⟩
  · rintro ⟨c, h1, h2, h3⟩
    obtain ⟨k, held, o, hm, ha⟩ := (step_wide_iff st (by omega)).mp h3
    obtain ⟨ha1, ha2⟩ := (accept_wide (by omega)).mp ha
    exact (key hm).mpr ⟨c.toNat, h1, h2, ha1, ha2⟩

end Scan

end ExactJSON
