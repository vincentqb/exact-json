module

public import ExactJSON.SpecRender

public section

namespace ExactJSON

open Rfc8259

private theorem span_loop_all (p : Char → Bool) : ∀ (l acc token rest : List Char),
    List.span.loop p l acc = (token, rest) → (∀ c ∈ acc, p c = true) → ∀ c ∈ token, p c = true
  | [], acc, token, rest, h, hacc => by
    simp only [List.span.loop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro c hc
    exact hacc c (List.mem_reverse.mp hc)
  | a :: l, acc, token, rest, h, hacc => by
    simp only [List.span.loop] at h
    split at h
    · rename_i ha
      exact span_loop_all p l (a :: acc) token rest h (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ha
        · exact hacc c hc)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro c hc
      exact hacc c (List.mem_reverse.mp hc)

private theorem ws_nil : Ws [] := fun _ h => absurd h List.not_mem_nil

private theorem ws_cons {c : Char} {w : List Char} (hc : isWs c = true) (hw : Ws w) : Ws (c :: w) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · simp only [isWs, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with ((h | h) | h) | h <;> simp [h]
  · exact hw d hd

private theorem skipWs_split : ∀ (l : List Char), ∃ w, l = w ++ skipWs l ∧ Ws w
  | [] => ⟨[], rfl, ws_nil⟩
  | c :: rest => by
    simp only [skipWs]
    split
    · rename_i hc
      obtain ⟨w, hw, hws⟩ := skipWs_split rest
      exact ⟨c :: w, by rw [List.cons_append, ← hw], ws_cons hc hws⟩
    · exact ⟨[], rfl, ws_nil⟩

private theorem chars_sound (input acc : List Char) :
    ∀ (cs after : List Char), chars input acc = .ok (cs, after) →
      ∃ body held, input = body ++ '"' :: after ∧ Chars body held ∧ cs = acc.reverse ++ held := by
  fun_induction chars input acc
  all_goals intro cs after h
  all_goals try (cases h; done)
  case case2 rest acc =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], [], rfl, .nil, by simp⟩
  case case4 a b c d rest acc u hu hrange ih =>
    obtain ⟨body, held, rfl, hch, rfl⟩ := ih cs after h
    refine ⟨'\\' :: 'u' :: a :: b :: c :: d :: body, Char.ofNat u :: held, rfl,
      .unicode hu (by simpa using hrange) hch, by simp⟩
  case case5 a b c d acc u hu hnot hhigh e f g hh after' low hlow hrange ih =>
    obtain ⟨body, held, rfl, hch, rfl⟩ := ih cs after h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hnot
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
    refine ⟨'\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: hh :: body, _ :: held, rfl,
      .surrogates hu hnot.1 hhigh hlow hrange.1 hrange.2 hch, by simp⟩
  case case10 e rest acc _ c hc ih =>
    obtain ⟨body, held, rfl, hch, rfl⟩ := ih cs after h
    exact ⟨'\\' :: e :: body, c :: held, rfl, .escape hc hch, by simp⟩
  case case13 c rest acc hq _ hb hlow ih =>
    by_cases hc : c = '\\'
    · subst hc
      cases rest with
      | nil => simp [chars] at h
      | cons e rest' => exact absurd (hb e rest' rfl rfl) id
    · obtain ⟨body, held, rfl, hch, rfl⟩ := ih cs after h
      have h32 : 0x20 ≤ c.toNat := by
        rw [UInt32.lt_iff_toNat_lt] at hlow
        exact Nat.le_of_not_lt hlow
      exact ⟨c :: body, c :: held, rfl, .plain h32 hq hc hch, by simp⟩

private theorem span_isDigit {l ds rest : List Char} (h : l.span Char.isDigit = (ds, rest)) :
    l = ds ++ rest ∧ ∀ c ∈ ds, c.isDigit = true :=
  ⟨span_append _ _ _ _ h, span_loop_all _ l [] ds rest h (fun _ hc => absurd hc List.not_mem_nil)⟩

private theorem span_isDigit_proj (l : List Char) :
    l = (l.span Char.isDigit).1 ++ (l.span Char.isDigit).2 ∧ ∀ c ∈ (l.span Char.isDigit).1, c.isDigit = true :=
  span_isDigit (l := l) (ds := (l.span Char.isDigit).1) (rest := (l.span Char.isDigit).2) rfl

private theorem whole_of {whole : List Char} (hdig : ∀ c ∈ whole, c.isDigit = true) (hne : ¬whole.isEmpty = true)
    (hzero : ¬(whole.head? == some '0' && decide (whole.length > 1)) = true) : Whole whole := by
  refine ⟨⟨fun h => hne (by simp [h]), hdig⟩, fun h0 => ?_⟩
  match whole, h0, hzero with
  | [c], h0, _ => simp only [List.head?_cons, Option.some.injEq] at h0; rw [h0]
  | c :: d :: rest, h0, hzero => simp [h0] at hzero

private theorem numberValue_sound {token : List Char} {v : Value} (h : numberValue token = .ok v) :
    Number token v := by
  have hsign : token = (if (numberSign token).1 then ['-'] else []) ++ (numberSign token).2 := by
    unfold numberSign; split <;> simp
  unfold numberValue at h
  cases hs : numberSign token with
  | mk negative t =>
  rw [hs] at hsign
  simp only [hs] at h
  cases hw : t.span Char.isDigit with
  | mk whole t1 =>
  obtain ⟨ht, hdig⟩ := span_isDigit hw
  simp only [hw] at h
  split at h
  · cases h
  rename_i hne
  split at h
  · cases h
  rename_i hzero
  split at h
  · cases h
  rename_i fr fraction t2 hfr
  split at h
  · cases h
  · cases h
  rename_i ex exponent hex
  have hF : ∃ f, t1 = f ++ t2 ∧ Fraction f fraction := by
    split at hfr
    · rename_i t3
      split at hfr
      · cases hfr
      rename_i hne3
      simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr
      obtain ⟨ht3, hd3⟩ := span_isDigit_proj t3
      exact ⟨'.' :: (List.span Char.isDigit t3).fst, by rw [List.cons_append, ← ht3],
        .some ⟨fun he => hne3 (by simp [he]), hd3⟩⟩
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr
      exact ⟨[], rfl, .none⟩
  have hE : Exponent t2 exponent := by
    split at hex
    · rename_i e t4
      split at hex
      · rename_i he
        split at hex
        · cases hex
        rename_i hne4
        simp only [Except.ok.injEq, Prod.mk.injEq] at hex
        obtain ⟨rfl, hrest⟩ := hex
        have he' : e = 'e' ∨ e = 'E' := by simpa using he
        obtain ⟨ht4, hd4⟩ := span_isDigit_proj (exponentSign t4).snd
        rw [hrest, List.append_nil] at ht4
        have hd : Digits (List.span Char.isDigit (exponentSign t4).snd).fst := ⟨fun h0 => hne4 (by simp [h0]), hd4⟩
        unfold exponentSign at ht4 hd ⊢
        split
        · rename_i t5
          simp only at ht4 hd ⊢
          have hm := Exponent.minus he' hd
          rw [← ht4] at hm
          simpa [← ht4] using hm
        · rename_i t5
          simp only at ht4 hd ⊢
          have hm := Exponent.plus he' hd
          rw [← ht4] at hm
          simpa [← ht4] using hm
        · simp only at ht4 hd ⊢
          have hm := Exponent.plain he' hd
          rw [← ht4] at hm
          simpa [← ht4] using hm
      · simp at hex
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, -⟩ := hex
      exact .none
  obtain ⟨f, hf, hfrac⟩ := hF
  refine ⟨negative, whole, f, t2, fraction, exponent, ?_, whole_of hdig hne hzero, hfrac, hE, ?_⟩
  · rw [hsign, ht, hf]
    simp
  · unfold numberOf
    cases fraction <;> cases exponent <;> simp only at h <;> exact (Except.ok.inj h).symm

/-- What the reader's table of members gives is a table of those members. -/
theorem table_sound {l : List (String × Value)} {t : Value} (h : table l = .ok t) :
    ∃ ms : Members none, t = .table ms ∧ ms.toList.Perm l := by
  unfold table at h
  dsimp only at h
  split at h
  · rename_i hn
    cases h
    have hs := List.pairwise_mergeSort (le := fun a b : String × Value => decide (a.1 ≤ b.1))
      (fun _ _ _ hab hbc => decide_eq_true (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        rcases (Std.le_total : a.1 ≤ b.1 ∨ b.1 ≤ a.1) with h | h
        · simp [h]
        · simp [h]) l
    refine ⟨_, rfl, ?_⟩
    rw [Members.toList_ofSorted_none (List.pairwise_map.mpr (pairwise_lt_of_neighboursDistinct hs hn))]
    exact List.mergeSort_perm _ _
  · cases h

private theorem reader_sound (fuel : Nat) :
    (∀ (input : List Char) (v : Value) (rest : List Char), value fuel input = .ok (v, rest) →
      ∃ cs, input = cs ++ rest ∧ Val cs v) ∧
    (∀ (input : List Char) (acc : Array Value) (v : Value) (rest : List Char),
      elements fuel input acc = .ok (v, rest) →
      ∃ cs b vs, input = cs ++ b ++ ']' :: rest ∧ Elements cs vs ∧ Ws b ∧ v = .array ⟨acc.toList ++ vs⟩) ∧
    (∀ (input : List Char) (acc : Array (String × Value)) (v : Value) (rest : List Char),
      members fuel input acc = .ok (v, rest) →
      ∃ cs b ms, input = cs ++ b ++ '}' :: rest ∧ Pairs cs ms ∧ Ws b ∧ table (acc.toList ++ ms) = .ok v) := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  | succ fuel ih =>
    obtain ⟨ihV, ihE, ihM⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro input v rest h
      unfold value at h
      split at h
      · cases h
        exact ⟨['n', 'u', 'l', 'l'], rfl, .null⟩
      · cases h
        exact ⟨['t', 'r', 'u', 'e'], rfl, .true⟩
      · cases h
        exact ⟨['f', 'a', 'l', 's', 'e'], rfl, .false⟩
      · rename_i rest'
        split at h
        · rename_i cs after hcs
          cases h
          obtain ⟨body, held, hbody, hch, hheld⟩ := chars_sound _ _ _ _ hcs
          subst hbody
          exact ⟨'"' :: body ++ ['"'], by simp, .string ⟨body, held, rfl, hch, by simp [hheld]⟩⟩
        · cases h
      · rename_i rest'
        obtain ⟨w, hw, hws⟩ := skipWs_split rest'
        split at h
        · rename_i after hsk
          cases h
          rw [hsk] at hw
          exact ⟨'[' :: w ++ [']'], by rw [hw]; simp, .emptyArray hws⟩
        · obtain ⟨cs, b, vs, hin, hel, hb, rfl⟩ := ihE _ _ _ _ h
          refine ⟨'[' :: w ++ cs ++ b ++ [']'], ?_, ?_⟩
          · rw [hw, hin]
            simp
          · have := Val.array hws hel hb
            simpa using this
      · rename_i rest'
        obtain ⟨w, hw, hws⟩ := skipWs_split rest'
        split at h
        · rename_i after hsk
          cases h
          rw [hsk] at hw
          exact ⟨'{' :: w ++ ['}'], by rw [hw]; simp, .emptyTable hws⟩
        · obtain ⟨cs, b, ms, hin, hmem, hb, ht⟩ := ihM _ _ _ _ h
          simp only [List.nil_append] at ht
          obtain ⟨t, rfl, hperm⟩ := table_sound ht
          refine ⟨'{' :: w ++ cs ++ b ++ ['}'], ?_, Val.table hws hmem hb hperm⟩
          rw [hw, hin]
          simp
      · split at h
        rename_i token rest' hspan
        split at h
        · cases h
        · split at h
          · rename_i w hw
            cases h
            exact ⟨token, span_append _ _ _ _ hspan, .number (numberValue_sound hw)⟩
          · cases h
    · intro input acc v rest h
      unfold elements at h
      split at h
      · rename_i item rest1 hitem
        obtain ⟨cs1, rfl, hval⟩ := ihV _ _ _ hitem
        obtain ⟨w1, hw1, hws1⟩ := skipWs_split rest1
        split at h
        · rename_i after hsk
          obtain ⟨w2, hw2, hws2⟩ := skipWs_split after
          obtain ⟨cs', b, vs, hin, hel, hb, rfl⟩ := ihE _ _ _ _ h
          refine ⟨cs1 ++ w1 ++ ',' :: w2 ++ cs', b, item :: vs, ?_, .cons hval hws1 hws2 hel, hb, ?_⟩
          · rw [hw1, hsk, hw2, hin]
            simp
          · simp
        · rename_i after hsk
          cases h
          refine ⟨cs1, w1, [item], ?_, .last hval, hws1, ?_⟩
          · rw [hw1, hsk]
            simp
          · cases acc
            simp [Array.push]
        · cases h
      · cases h
    · intro input acc v rest h
      unfold members at h
      split at h
      · rename_i rest0
        split at h
        · rename_i key afterKey hkey
          obtain ⟨body, held, hrest0, hch, hkeyeq⟩ := chars_sound _ _ _ _ hkey
          have hstr : Str ('"' :: body ++ ['"']) (String.ofList key) := ⟨body, held, rfl, hch, by simp [hkeyeq]⟩
          obtain ⟨w1, hw1, hws1⟩ := skipWs_split afterKey
          split at h
          · rename_i afterColon hcolon
            obtain ⟨w2, hw2, hws2⟩ := skipWs_split afterColon
            split at h
            · rename_i item afterValue hitem
              obtain ⟨cs1, hcs1, hval⟩ := ihV _ _ _ hitem
              obtain ⟨w3, hw3, hws3⟩ := skipWs_split afterValue
              split at h
              · rename_i after hsk
                obtain ⟨w4, hw4, hws4⟩ := skipWs_split after
                obtain ⟨cs', b, ms, hin, hmem, hb, ht⟩ := ihM _ _ _ _ h
                refine ⟨('"' :: body ++ ['"']) ++ w1 ++ ':' :: w2 ++ cs1 ++ w3 ++ ',' :: w4 ++ cs', b,
                  (String.ofList key, item) :: ms, ?_, .cons hstr hws1 hws2 hval hws3 hws4 hmem, hb, ?_⟩
                · rw [hrest0, hw1, hcolon, hw2, hcs1, hw3, hsk, hw4, hin]
                  simp
                · simpa using ht
              · rename_i after hsk
                split at h
                · rename_i t ht
                  cases h
                  refine ⟨('"' :: body ++ ['"']) ++ w1 ++ ':' :: w2 ++ cs1, w3, [(String.ofList key, item)], ?_,
                    .last hstr hws1 hws2 hval, hws3, ?_⟩
                  · rw [hrest0, hw1, hcolon, hw2, hcs1, hw3, hsk]
                    simp
                  · simpa using ht
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h

theorem Rfc8259.read_sound (s : String) (v : Value) (h : Rfc8259.read? s = some v) : Rfc8259.Strict s.toList v := by
  unfold read? Rfc8259.read at h
  split at h
  · rename_i w rest hw
    split at h
    · rename_i hrest
      simp only [Except.toOption, Option.some.injEq] at h
      subst h
      obtain ⟨a, ha, hwsa⟩ := skipWs_split s.toList
      obtain ⟨cs, hcs, hval⟩ := (reader_sound _).1 _ _ _ hw
      obtain ⟨c, hc, hwsc⟩ := skipWs_split rest
      rw [hrest, List.append_nil] at hc
      exact ⟨a, cs, c, by rw [ha, hcs, hc]; simp, hwsa, hval, hwsc⟩
    · cases h
  · cases h

end ExactJSON
