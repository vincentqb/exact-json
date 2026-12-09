module

public import ExactTOML.Read
public import ExactTOML.BuildLaws
public import ExactJSON.StreamLaws
meta import ExactJSON.Kill

/-!
The reader of `ExactTOML.Read` reads a text exactly when the text holds a value by the relations of
`ExactTOML.Grammar`, no deeper than the bound (`read_text`). What each of its functions reads holds by its relation
(`val_sound`, `exprs_sound`, `text_sound`), and each reads whatever holds, within the bound, as what holds
(`val_complete`, `exprs_complete`, `text_complete`). The bound is spent as `ExactTOML.BuildLaws` shows the table
deep: a key/value pair as deep as the tables that hold it, its names and its value, and a header's names as deep as
the tables they go through; so a text no deeper than the bound is never refused for depth.
-/

public section

namespace ExactJSON.TOML

/-! ### What starts keys and values -/

/-- A character that starts a simple key: a quotation mark, an apostrophe, or a character of an unquoted key. -/
def KeyStart (c : Char) : Prop := c = '"' ∨ c = '\'' ∨ unquotedKeyChar c = true

theorem simpleKey?_head {s r : List Char} {k : String} (h : simpleKey? s = some (k, r)) :
    ∃ c t, s = c :: t ∧ KeyStart c := by
  unfold simpleKey? at h
  split at h
  · exact ⟨_, _, rfl, .inl rfl⟩
  · exact ⟨_, _, rfl, .inr (.inl rfl)⟩
  · cases s with
    | nil => simp at h
    | cons c t =>
      refine ⟨c, t, rfl, .inr (.inr ?_)⟩
      cases hc : unquotedKeyChar c
      · simp [List.takeWhile, hc] at h
      · rfl

theorem Key.head {s r : List Char} {ks : List String} (h : Key s ks r) : ∃ c t, s = c :: t ∧ KeyStart c := by
  cases h with
  | simple hk _ => exact simpleKey?_head hk
  | dotted hk _ _ => exact simpleKey?_head hk

theorem Key.ne_nil {s r : List Char} {ks : List String} (h : Key s ks r) : ks ≠ [] := by
  cases h <;> simp

theorem KeyStart.ne {c : Char} (hc : KeyStart c) {x : Char}
    (hx : x = '[' ∨ x = '}' ∨ x = '#' ∨ x = '\n' ∨ x = '\r' ∨ x = ' ' ∨ x = '\t') : c ≠ x := by
  rintro rfl
  unfold KeyStart at hc
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hc <;> decide

theorem ws_cons {c : Char} (t : List Char) (hc : wschar c = false) : ws (c :: t) = c :: t := by
  simp [ws, List.dropWhile, hc]

theorem KeyStart.not_ws {c : Char} (hc : KeyStart c) : wschar c = false := by
  have h1 : c ≠ ' ' := hc.ne (by simp)
  have h2 : c ≠ '\t' := hc.ne (by simp)
  simp [wschar, h1, h2]

theorem comment?_cons {c : Char} (t : List Char) (hc : c ≠ '#') : comment? (c :: t) = none := by
  unfold comment?
  split
  · rename_i r heq
    simp only [List.cons.injEq] at heq
    exact absurd heq.1 hc
  · rfl

theorem newline?_cons {c : Char} (t : List Char) (h1 : c ≠ '\n') (h2 : c ≠ '\r') : newline? (c :: t) = none := by
  unfold newline?
  split
  · rename_i r heq
    simp only [List.cons.injEq] at heq
    exact absurd heq.1 h1
  · rename_i r heq
    simp only [List.cons.injEq] at heq
    exact absurd heq.1 h2
  · rfl

theorem endOfLine?_none {s t : List Char} {c : Char} (hw : ws s = c :: t) (h1 : c ≠ '#') (h2 : c ≠ '\n')
    (h3 : c ≠ '\r') : endOfLine? s = none := by
  unfold endOfLine?
  rw [hw, comment?_cons t h1]
  exact newline?_cons t h2 h3

theorem endOfLine?_bracket {s r t : List Char} (h : endOfLine? s = some r) : ws s ≠ '[' :: t := by
  intro hw
  rw [endOfLine?_none hw (by decide) (by decide) (by decide)] at h
  cases h

theorem Key.not_bracket {t u t' : List Char} {ks : List String} (h : Key (ws t) ks u) : t ≠ '[' :: t' := by
  rintro rfl
  rw [ws_cons _ (by decide)] at h
  obtain ⟨c, t'', he, hc⟩ := h.head
  cases he
  exact hc.ne (by simp) rfl

theorem fullDate?_none {c : Char} {t : List Char} (hc : c.isDigit = false) : fullDate? (c :: t) = none := by
  unfold fullDate?
  split
  · rename_i y₁ y₂ y₃ y₄ m₁ m₂ d₁ d₂ r heq
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    simp [decimalDigits?, hc]
  · rfl

theorem partialTime?_none {c : Char} {t : List Char} (hc : c.isDigit = false) : partialTime? (c :: t) = none := by
  unfold partialTime?
  split
  · rename_i h₁ h₂ m₁ m₂ r heq
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    simp [decimalDigits?, hc]
  · rfl

theorem dateTime?_none {c : Char} {t : List Char} (hc : c.isDigit = false) : dateTime? (c :: t) = none := by
  unfold dateTime?
  rw [fullDate?_none hc]
  simp [partialTime?_none hc]

theorem scalar?_bracket (t : List Char) : scalar? ('[' :: t) = none := by
  simp [scalar?, string?, dateTime?_none (c := '[') (by decide), prefixed?, decimal?, sign, unsignedDec?]

theorem scalar?_brace (t : List Char) : scalar? ('{' :: t) = none := by
  simp [scalar?, string?, dateTime?_none (c := '{') (by decide), prefixed?, decimal?, sign, unsignedDec?]

theorem scalar?_close (t : List Char) : scalar? (']' :: t) = none := by
  simp [scalar?, string?, dateTime?_none (c := ']') (by decide), prefixed?, decimal?, sign, unsignedDec?]

theorem Val.not_close {s r t : List Char} {v : Value} (h : Val s v r) : s ≠ ']' :: t := by
  rintro rfl
  cases h with
  | scalar h =>
    rw [scalar?_close] at h
    cases h

theorem KeyVal.not_close {s r t : List Char} {kv : List String × Value} (h : KeyVal s kv r) : s ≠ '}' :: t := by
  rintro rfl
  cases h with
  | mk hK _ _ =>
    obtain ⟨c, t', he, hc⟩ := hK.head
    cases he
    exact hc.ne (by simp) rfl

theorem KeyVal.head {s r : List Char} {kv : List String × Value} (h : KeyVal s kv r) :
    ∃ c t, s = c :: t ∧ KeyStart c := by
  cases h with
  | mk hK _ _ => exact hK.head

theorem KeyVal.ne_nil {s r : List Char} {k : List String} {v : Value} (h : KeyVal s (k, v) r) : k ≠ [] := by
  cases h with
  | mk hK _ _ => exact hK.ne_nil

/-! ### Keys -/

theorem keyLoop_sound {n : Nat} {s₀ s : List Char} {hs : s.length ≤ s₀.length} {acc ps : List (String × List Char)}
    {r : Rest s₀} (h : keyLoop n s₀ s hs acc = .ok (ps, r)) :
    ∃ ns, ps = acc.reverse ++ ns ∧ Key s (ns.map (·.1)) r.1 ∧ ns.length ≤ n := by
  rw [keyLoop.eq_1] at h
  split at h
  · cases h
  · rename_i k r' hkF
    have hl := simpleKeyF?_length hkF
    have hk : simpleKey? s = some (k, r') := by rw [← simpleKeyF?_eq]; exact hkF
    split at h
    · cases h
    · rename_i hn
      split at h
      · rename_i t hw
        have hlt : (ws t).length < s.length := by
          have h2 := ws_length r'
          have h3 := ws_length t
          rw [hw, List.length_cons] at h2
          omega
        obtain ⟨ns, rfl, hK, hns⟩ := keyLoop_sound h
        exact ⟨(k, s) :: ns, by simp, .dotted hk hw hK, by simp only [List.length_cons]; omega⟩
      · rename_i hw
        cases h
        refine ⟨[(k, s)], by simp, .simple hk ?_, by simp only [List.length_cons, List.length_nil]; omega⟩
        intro he
        cases hws : ws r' with
        | nil =>
          rw [hws] at he
          cases he
        | cons c t =>
          rw [hws] at he
          cases he
          exact hw t hws
termination_by s.length
decreasing_by exact hlt

theorem keyLoop_complete {s r : List Char} {ks : List String} (h : Key s ks r) :
    ∀ {n : Nat}, ks.length ≤ n → ∀ (s₀ : List Char) (hs : s.length ≤ s₀.length) (acc : List (String × List Char)),
      ∃ ns hr, keyLoop n s₀ s hs acc = .ok (acc.reverse ++ ns, ⟨r, hr⟩) ∧ ns.map (·.1) = ks := by
  induction h with
  | @simple s r k hk hd =>
    intro n hn s₀ hs acc
    rw [keyLoop.eq_1]
    split
    · rename_i hk'
      rw [simpleKeyF?_eq, hk] at hk'
      cases hk'
    · rename_i k' r' hk'
      rw [simpleKeyF?_eq, hk] at hk'
      cases hk'
      rw [ite_eq_right (by simp only [List.length_cons, List.length_nil] at hn; omega)]
      split
      · rename_i t hw
        exact absurd (by rw [hw]; rfl) hd
      · exact ⟨[(k, s)], by have := simpleKeyF?_length hk'; omega, by simp, rfl⟩
  | @dotted s r t u k ks hk hw hK ih =>
    intro n hn s₀ hs acc
    rw [keyLoop.eq_1]
    split
    · rename_i hk'
      rw [simpleKeyF?_eq, hk] at hk'
      cases hk'
    · rename_i k' r' hk'
      rw [simpleKeyF?_eq, hk] at hk'
      cases hk'
      rw [ite_eq_right (by simp only [List.length_cons] at hn; omega)]
      split
      · rename_i t' hw'
        rw [hw] at hw'
        cases hw'
        obtain ⟨ns, hr, he, hns⟩ := ih (n := n - 1) (by simp only [List.length_cons] at hn; omega) s₀ _
          ((k, s) :: acc)
        exact ⟨(k, s) :: ns, hr, by rw [he]; simp, by simp [hns]⟩
      · rename_i hw'
        exact absurd hw (hw' t)

/-! ### Soundness of values -/

mutual

theorem val_sound {d : Nat} {s₀ s : List Char} {hs : s.length ≤ s₀.length} {v : Value} {r : Rest s₀}
    (h : val d s₀ s hs = .ok (v, r)) : Val s v r.1 := by
  unfold val at h
  split at h
  · rename_i t hs'
    split at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i xs r' he
        cases h
        have hlt : (wscn t).length < ('[' :: t).length := by
          have := wscn_length t
          simp only [List.length_cons]
          omega
        obtain ⟨xs', hxs, hV⟩ := values_sound he
        simp only [List.reverse_nil, List.nil_append] at hxs
        subst hxs
        exact .array hV
      · cases h
  · rename_i t hs'
    split at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i ms ix r' he
        cases h
        have hlt : (wscn t).length < ('{' :: t).length := by
          have := wscn_length t
          simp only [List.length_cons]
          omega
        obtain ⟨kvs, hK, hF, -⟩ := keyVals_sound he TableGood.empty
        refine .inlineTable hK ?_
        have hF' : kvs.foldlM (fun ms kv => put 0 ms kv.1 kv.2) [] = some (absM ms) := hF
        rw [inlineTable, hF', Option.map_some, toValue_abs, abs_table]
      · cases h
  · split at h
    · rename_i v' r' hv
      cases h
      exact .scalar (by rw [← scalarF?_eq]; exact hv)
    · cases h
termination_by (s.length, 0)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem values_sound {d : Nat} {s₀ s : List Char} {hs : s.length ≤ s₀.length} {acc ys : List Value} {r : Rest s₀}
    (h : values d s₀ s hs acc = .ok (ys, r)) : ∃ xs, ys = acc.reverse ++ xs ∧ Values s xs r.1 := by
  unfold values at h
  split at h
  · rename_i r' hs'
    cases h
    exact ⟨[], by simp, .nil⟩
  · split at h
    · cases h
    · rename_i x t ht hx
      have hX := val_sound hx
      split at h
      · rename_i r' hw
        cases h
        exact ⟨[x], by simp, .last hX hw⟩
      · rename_i u hw
        have hlt : (wscn u).length < s.length := by
          have h1 := wscn_length t
          have h2 := wscn_length u
          rw [hw, List.length_cons] at h1
          omega
        obtain ⟨xs, hys, hV⟩ := values_sound h
        exact ⟨x :: xs, by rw [hys]; simp, .cons hX hw hV⟩
      · cases h
termination_by (s.length, 1)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem keyVals_sound {d : Nat} {s₀ s : List Char} {hs : s.length ≤ s₀.length} {ms : Array (String × Tree)}
    {ix : Index} {F : Members} {r : Rest s₀} (h : keyVals d s₀ s hs ms ix = .ok (F, r)) (hg : TableGood ms ix) :
    ∃ kvs, KeyVals s kvs r.1 ∧ kvs.foldlM (fun ms kv => put 0 ms kv.1 kv.2) (absM ms) = some (absM F.1) ∧
      TableGood F.1 F.2 := by
  unfold keyVals at h
  split at h
  · rename_i r' hs'
    cases h
    exact ⟨[], .nil, rfl, hg⟩
  · split at h
    · cases h
    · rename_i ps v t ht hkv
      have hKV := keyVal_sound hkv
      split at h
      · cases h
      · rename_i ms' ix' hput
        have hA := tput_agrees 0 (ps.map (·.1)) v hg
        rw [hput] at hA
        obtain ⟨hpm, hg'⟩ := hA
        split at h
        · rename_i r' hw
          cases h
          exact ⟨[(ps.map (·.1), v)], .last hKV hw, by simp [List.foldlM_cons, hpm], hg'⟩
        · rename_i u hw
          have hlt : (wscn u).length < s.length := by
            have h1 := wscn_length t
            have h2 := wscn_length u
            rw [hw, List.length_cons] at h1
            omega
          obtain ⟨kvs, hK, hF, hgF⟩ := keyVals_sound h hg'
          exact ⟨(ps.map (·.1), v) :: kvs, .cons hKV hw hK, by rw [List.foldlM_cons, hpm]; exact hF, hgF⟩
        · cases h
termination_by (s.length, 1)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem keyVal_sound {d : Nat} {s : List Char} {ps : List (String × List Char)} {v : Value}
    {r : {r : List Char // r.length < s.length}} (h : keyVal d s = .ok ((ps, v), r)) :
    KeyVal s (ps.map (·.1), v) r.1 := by
  unfold keyVal at h
  split at h
  · cases h
  · rename_i ps' t ht hkl
    obtain ⟨ns, hps, hK, -⟩ := keyLoop_sound hkl
    simp only [List.reverse_nil, List.nil_append] at hps
    subst hps
    split at h
    · rename_i u hw
      split at h
      · rename_i v' r' hr hv
        have hlt : (ws u).length < s.length := by
          have h1 := ws_length t
          have h2 := ws_length u
          rw [hw, List.length_cons] at h1
          omega
        cases h
        exact .mk hK hw (val_sound hv)
      · cases h
    · cases h
termination_by (s.length, 0)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

end

/-! ### Completeness of values -/

theorem agrees_some {r : Except Why Members} {x : List (String × Node)} (h : Agrees r (some x)) :
    ∃ ms ix, r = .ok (ms, ix) ∧ x = absM ms ∧ TableGood ms ix := by
  unfold Agrees at h
  split at h
  · rename_i ms ix
    obtain ⟨h1, h2⟩ := h
    exact ⟨ms, ix, rfl, Option.some.inj h1, h2⟩
  · cases h

mutual

theorem val_complete {s r : List Char} {v : Value} (h : Val s v r) {d : Nat} (hd : v.depth ≤ d) (s₀ : List Char)
    (hs : s.length ≤ s₀.length) : ∃ hr, val d s₀ s hs = .ok (v, ⟨r, hr⟩) := by
  cases h with
  | scalar hv =>
    unfold val
    split
    · rw [scalar?_bracket] at hv
      cases hv
    · rw [scalar?_brace] at hv
      cases hv
    · split
      · rename_i v' r' hv'
        have hl := scalarF?_length hv'
        rw [scalarF?_eq, hv] at hv'
        cases hv'
        exact ⟨by omega, rfl⟩
      · rename_i hv'
        rw [scalarF?_eq, hv] at hv'
        cases hv'
  | @array t _ xs hV =>
    have hd' : itemsDepth xs + 1 ≤ d := hd
    have hlt : (wscn t).length < ('[' :: t).length := by
      have := wscn_length t
      simp only [List.length_cons]
      omega
    obtain ⟨hr, he⟩ := values_complete hV (d := d - 1)
      (fun x hx => by have := le_itemsDepth hx; omega) s₀
      (by have := wscn_length t; simp only [List.length_cons] at hs; omega) []
    rw [val.eq_1, ite_eq_right (by omega)]
    simp only [List.reverse_nil, List.nil_append] at he
    refine ⟨hr, ?_⟩
    dsimp only
    rw [he]
  | @inlineTable t _ kvs _ hK hv =>
    have hlt : (wscn t).length < ('{' :: t).length := by
      have := wscn_length t
      simp only [List.length_cons]
      omega
    obtain ⟨F, hF, rfl⟩ := inlineTable_some hv
    obtain ⟨ms, ix, hr, he, hms, -⟩ := keyVals_complete hK (d := d)
      (fun kv hkv => Nat.le_trans (inlineTable_lower hv kv hkv) hd) s₀
      (by have := wscn_length t; simp only [List.length_cons] at hs; omega)
      TableGood.empty hF
    have hd0 : d ≠ 0 := by
      have := inlineTable_depth hv
      omega
    rw [val.eq_2, ite_eq_right hd0]
    refine ⟨hr, ?_⟩
    dsimp only
    rw [he]
    dsimp only
    rw [toValue_abs, abs_table, hms]
termination_by (s.length, 0)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem values_complete {s r : List Char} {xs : List Value} (h : Values s xs r) {d : Nat}
    (hd : ∀ x ∈ xs, x.depth ≤ d) (s₀ : List Char) (hs : s.length ≤ s₀.length) (acc : List Value) :
    ∃ hr, values d s₀ s hs acc = .ok (acc.reverse ++ xs, ⟨r, hr⟩) := by
  cases h with
  | nil =>
    rw [values.eq_1]
    exact ⟨by simp only [List.length_cons] at hs; omega, by simp⟩
  | @last _ t _ x hX hw =>
    obtain ⟨ht, he⟩ := val_complete hX (hd x List.mem_cons_self) s (Nat.le_refl _)
    rw [values.eq_2 _ _ _ _ _ (fun r' _ hs' _ => hX.not_close hs')]
    rw [he]
    dsimp only
    split
    · rename_i r' hw'
      rw [hw] at hw'
      cases hw'
      exact ⟨by have h1 := wscn_length t; rw [hw, List.length_cons] at h1; omega, by simp⟩
    · rename_i u hw'
      rw [hw] at hw'
      cases hw'
    · rename_i hn1 hn2
      exact absurd hw (hn1 r)
  | @cons _ t u _ x xs' hX hw hV =>
    obtain ⟨ht, he⟩ := val_complete hX (hd x List.mem_cons_self) s (Nat.le_refl _)
    have hlt : (wscn u).length < s.length := by
      have h1 := wscn_length t
      have h2 := wscn_length u
      rw [hw, List.length_cons] at h1
      omega
    rw [values.eq_2 _ _ _ _ _ (fun r' _ hs' _ => hX.not_close hs')]
    rw [he]
    dsimp only
    split
    · rename_i r' hw'
      rw [hw] at hw'
      cases hw'
    · rename_i u' hw'
      rw [hw] at hw'
      cases hw'
      obtain ⟨hr, he'⟩ := values_complete hV (fun y hy => hd y (List.mem_cons_of_mem _ hy)) s₀ _ (x :: acc)
      exact ⟨hr, by rw [he']; simp⟩
    · rename_i hn1 hn2
      exact absurd hw (hn2 u)
termination_by (s.length, 1)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem keyVals_complete {s r : List Char} {kvs : List (List String × Value)} (h : KeyVals s kvs r) {d : Nat}
    (hd : ∀ kv ∈ kvs, kv.1.length + kv.2.depth ≤ d) (s₀ : List Char) (hs : s.length ≤ s₀.length)
    {ms : Array (String × Tree)} {ix : Index} (hg : TableGood ms ix) {F : List (String × Node)}
    (hF : kvs.foldlM (fun ms kv => put 0 ms kv.1 kv.2) (absM ms) = some F) :
    ∃ ms' ix' hr, keyVals d s₀ s hs ms ix = .ok ((ms', ix'), ⟨r, hr⟩) ∧ absM ms' = F ∧ TableGood ms' ix' := by
  cases h with
  | nil =>
    cases hF
    rw [keyVals.eq_1]
    exact ⟨ms, ix, by simp only [List.length_cons] at hs; omega, rfl, rfl, hg⟩
  | @last _ t _ kv hKV hw =>
    obtain ⟨k, v⟩ := kv
    obtain ⟨ps, ht, he, hps⟩ := keyVal_complete hKV (hd _ List.mem_cons_self)
    rw [List.foldlM_cons] at hF
    obtain ⟨F₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hF
    cases h₂
    have hA := tput_agrees 0 k v hg
    rw [h₁] at hA
    obtain ⟨ms', ix', hT, rfl, hg'⟩ := agrees_some hA
    rw [keyVals.eq_2 _ _ _ _ _ _ (fun r' _ hs' _ => hKV.not_close hs')]
    rw [he]
    dsimp only
    rw [hps, hT]
    dsimp only
    split
    · rename_i r' hw'
      rw [hw] at hw'
      cases hw'
      exact ⟨ms', ix', by have h1 := wscn_length t; rw [hw, List.length_cons] at h1; omega, rfl, rfl, hg'⟩
    · rename_i u hw'
      rw [hw] at hw'
      cases hw'
    · rename_i hn1 hn2
      exact absurd hw (hn1 r)
  | @cons _ t u _ kv kvs' hKV hw hK =>
    obtain ⟨k, v⟩ := kv
    obtain ⟨ps, ht, he, hps⟩ := keyVal_complete hKV (hd _ List.mem_cons_self)
    rw [List.foldlM_cons] at hF
    obtain ⟨F₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hF
    have hA := tput_agrees 0 k v hg
    rw [h₁] at hA
    obtain ⟨ms₁, ix₁, hT, rfl, hg₁⟩ := agrees_some hA
    have hlt : (wscn u).length < s.length := by
      have h1 := wscn_length t
      have h2 := wscn_length u
      rw [hw, List.length_cons] at h1
      omega
    rw [keyVals.eq_2 _ _ _ _ _ _ (fun r' _ hs' _ => hKV.not_close hs')]
    rw [he]
    dsimp only
    rw [hps, hT]
    dsimp only
    split
    · rename_i r' hw'
      rw [hw] at hw'
      cases hw'
    · rename_i u' hw'
      rw [hw] at hw'
      cases hw'
      exact keyVals_complete hK (fun kv hkv => hd kv (List.mem_cons_of_mem _ hkv)) s₀ _ hg₁ h₂
    · rename_i hn1 hn2
      exact absurd hw (hn2 u)
termination_by (s.length, 1)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem keyVal_complete {s r : List Char} {k : List String} {v : Value} (h : KeyVal s (k, v) r) {d : Nat}
    (hd : k.length + v.depth ≤ d) :
    ∃ ps hr, keyVal d s = .ok ((ps, v), ⟨r, hr⟩) ∧ ps.map (·.1) = k := by
  cases h with
  | @mk _ t u _ _ _ hK hw hV =>
    obtain ⟨ns, ht, hkl, hns⟩ := keyLoop_complete hK (n := d) (by omega) s (Nat.le_refl _) []
    have hlt : (ws u).length < s.length := by
      have h1 := ws_length t
      have h2 := ws_length u
      rw [hw, List.length_cons] at h1
      omega
    have hlen : ns.length = k.length := by rw [← hns, List.length_map]
    obtain ⟨hr, hv⟩ := val_complete hV (d := d - ns.length) (by omega) (ws u) (Nat.le_refl _)
    rw [keyVal.eq_1, hkl]
    simp only [List.reverse_nil, List.nil_append]
    split
    · rename_i u' hw'
      rw [hw] at hw'
      cases hw'
      rw [hv]
      exact ⟨ns, Nat.lt_of_le_of_lt hr hlt, rfl, hns⟩
    · rename_i hn
      exact absurd hw (hn u)
termination_by (s.length, 0)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

end

/-! ### Expressions -/

theorem exprs_sound {d : Nat} {s : List Char} {root : Array (String × Tree)} {index : Index}
    {current : List String} {headers : Nat} {F : Members} (h : exprs d s root index current headers = .ok F)
    (hg : TableGood root index) :
    ∃ es st, Expressions s es ∧ es.foldlM State.step ⟨absM root, current, headers⟩ = some st ∧
      st.root = absM F.1 ∧ TableGood F.1 F.2 := by
  unfold exprs at h
  split at h
  · cases h
    exact ⟨[], _, .nil, rfl, rfl, hg⟩
  · rename_i c s'
    split at h
    · rename_i t hw
      split at h
      · cases h
      · rename_i ps u hu hkl
        obtain ⟨ns, hps, hK, -⟩ := keyLoop_sound hkl
        simp only [List.reverse_nil, List.nil_append] at hps
        subst hps
        split at h
        · rename_i w hu'
          split at h
          · cases h
          · rename_i r hl
            have hlt : r.length < (c :: s').length := by
              have h1 := ws_length (c :: s')
              have h2 := ws_length t
              have h3 := ws_length u
              have h4 := endOfLine?_length_le hl
              rw [hw] at h1
              rw [hu'] at h3
              simp only [List.length_cons] at h1 h3 ⊢
              omega
            split at h
            · cases h
            · rename_i root' index' hth
              split at h
              · have hA := tunderHeader_agrees (f := tappend) (g := appendTable) (fun hg => tappend_agrees _ hg)
                  (ps.map (·.1)) hg
                rw [hth] at hA
                obtain ⟨hroot, hg'⟩ := hA
                obtain ⟨es, st, hes, hst, hF, hgF⟩ := exprs_sound h hg'
                refine ⟨.arrayTable (ps.map (·.1)) :: es, st, .arrayTable hw hK hu' hl hes, ?_, hF, hgF⟩
                rw [List.foldlM_cons]
                simp only [State.step, hroot, Option.map_some]
                exact hst
              · cases h
        · cases h
    · rename_i t hn hw
      split at h
      · cases h
      · rename_i ps u hu hkl
        obtain ⟨ns, hps, hK, -⟩ := keyLoop_sound hkl
        simp only [List.reverse_nil, List.nil_append] at hps
        subst hps
        split at h
        · rename_i w hu'
          split at h
          · cases h
          · rename_i r hl
            have hlt : r.length < (c :: s').length := by
              have h1 := ws_length (c :: s')
              have h2 := ws_length t
              have h3 := ws_length u
              have h4 := endOfLine?_length_le hl
              rw [hw] at h1
              rw [hu'] at h3
              simp only [List.length_cons] at h1 h3 ⊢
              omega
            split at h
            · cases h
            · rename_i root' index' hth
              split at h
              · have hA := tunderHeader_agrees (f := tdefine) (g := defineTable) (fun hg => tdefine_agrees _ hg)
                  (ps.map (·.1)) hg
                rw [hth] at hA
                obtain ⟨hroot, hg'⟩ := hA
                obtain ⟨es, st, hes, hst, hF, hgF⟩ := exprs_sound h hg'
                refine ⟨.table (ps.map (·.1)) :: es, st, .table hw hK hu' hl hes, ?_, hF, hgF⟩
                rw [List.foldlM_cons]
                simp only [State.step, hroot, Option.map_some]
                exact hst
              · cases h
        · cases h
    · split at h
      · rename_i r hl
        have hlt : r.length < (c :: s').length := by
          rcases endOfLine?_length hl with h | h
          · exact h
          · cases h
        obtain ⟨es, st, hes, hst, hF, hgF⟩ := exprs_sound h hg
        exact ⟨es, st, .blank (by simp) hl hes, hst, hF, hgF⟩
      · split at h
        · cases h
        · rename_i ps v t ht hkv
          have hKV := keyVal_sound hkv
          split at h
          · cases h
          · rename_i r hl'
            have hlt : r.length < (c :: s').length := by
              have h1 := ws_length (c :: s')
              have h2 := endOfLine?_length_le hl'
              omega
            split at h
            · cases h
            · rename_i root' index' hwi
              have hA := twithin_agrees (f := fun ms ix => tput headers ms ix (ps.map (·.1)) v)
                (g := fun ms => put headers ms (ps.map (·.1)) v) (fun hg => tput_agrees _ _ _ hg) current hg
              rw [hwi] at hA
              obtain ⟨hroot, hg'⟩ := hA
              obtain ⟨es, st, hes, hst, hF, hgF⟩ := exprs_sound h hg'
              refine ⟨.keyval (ps.map (·.1)) v :: es, st, .keyval hKV hl' hes, ?_, hF, hgF⟩
              rw [List.foldlM_cons]
              simp only [State.step, hroot, Option.map_some]
              exact hst
termination_by s.length
decreasing_by
  all_goals
    subst_vars
    assumption

theorem keyval_depth {headers : Nat} {current k : List String} {v : Value} {root root₁ : List (String × Node)}
    (hk : k ≠ []) (h : within (fun ms => put headers ms k v) current root = some root₁) :
    pathDepth current root + k.length + v.depth ≤ tableDepth root₁ + 1 := by
  have h1 := within_lower (X := k.length + v.depth - 1)
    (fun {inner inner'} (h' : put headers inner k v = some inner') => by have := put_lower h'; omega) h
  have h2 : 1 ≤ k.length := by
    cases k with
    | nil => exact absurd rfl hk
    | cons _ _ => simp
  omega

theorem cons_of_ws {s t : List Char} {c : Char} (h : ws s = c :: t) : ∃ c' s', s = c' :: s' := by
  cases s with
  | nil => simp [ws] at h
  | cons c' s' => exact ⟨c', s', rfl⟩

theorem exprs_complete {d : Nat} {s : List Char} {es : List Expression} (h : Expressions s es) :
    ∀ {root : Array (String × Tree)} {index : Index} {current : List String} {headers : Nat} {st : State},
      TableGood root index → es.foldlM State.step ⟨absM root, current, headers⟩ = some st →
      tableDepth st.root + 1 ≤ d →
      ∃ root' index', exprs d s root index current headers = .ok (root', index') ∧ absM root' = st.root ∧
        TableGood root' index' := by
  induction h with
  | nil =>
    intro root index current headers st hg hst hd
    cases hst
    exact ⟨root, index, by rw [exprs.eq_1], rfl, hg⟩
  | @blank s r es hne hl hes ih =>
    intro root index current headers st hg hst hd
    obtain ⟨root', index', he, hr, hg'⟩ := ih hg hst hd
    refine ⟨root', index', ?_, hr, hg'⟩
    obtain ⟨c, s', rfl⟩ : ∃ c s', s = c :: s' := by
      cases s with
      | nil => exact absurd rfl hne
      | cons c s' => exact ⟨c, s', rfl⟩
    rw [exprs.eq_2]
    split
    · rename_i t hw
      exact absurd hw (endOfLine?_bracket hl)
    · rename_i t hn hw
      exact absurd hw (endOfLine?_bracket hl)
    · split
      · rename_i r' hl'
        rw [hl] at hl'
        cases hl'
        exact he
      · rename_i hl'
        rw [hl] at hl'
        cases hl'
  | @keyval s t r k v es hkv hl hes ih =>
    intro root index current headers st hg hst hd
    rw [List.foldlM_cons] at hst
    obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hst
    obtain ⟨root₁, hw₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
    dsimp only at hw₁ h₂
    have hA := twithin_agrees (f := fun ms ix => tput headers ms ix k v) (g := fun ms => put headers ms k v)
      (fun hg => tput_agrees headers k v hg) current hg
    rw [hw₁] at hA
    obtain ⟨rootT, indexT, hT, rfl, hgT⟩ := agrees_some hA
    have hd₁ := keyval_depth hkv.ne_nil hw₁
    have hmono := foldlM_step_mono (TableGood.wf hgT) h₂
    try dsimp only at hmono
    obtain ⟨root', index', he, hr, hg'⟩ := ih hgT h₂ hd
    refine ⟨root', index', ?_, hr, hg'⟩
    obtain ⟨c, t', hws, hc⟩ := hkv.head
    obtain ⟨c', s', rfl⟩ := cons_of_ws hws
    rw [exprs.eq_2]
    split
    · rename_i t₂ hw
      rw [hws] at hw
      cases hw
      exact absurd rfl (hc.ne (by simp))
    · rename_i t₂ hn hw
      rw [hws] at hw
      cases hw
      exact absurd rfl (hc.ne (by simp))
    · split
      · rename_i r' hl'
        rw [endOfLine?_none hws (hc.ne (by simp)) (hc.ne (by simp)) (hc.ne (by simp))] at hl'
        cases hl'
      · have hdk : k.length + v.depth ≤ d - tpathDepth current root index := by
          rw [tpathDepth_eq current hg]
          omega
        obtain ⟨ps, ht, hkv', hps⟩ := keyVal_complete hkv hdk
        rw [hkv']
        dsimp only
        split
        · rename_i hl'
          rw [hl] at hl'
          cases hl'
        · rename_i r' hl'
          rw [hl] at hl'
          cases hl'
          rw [hps, hT]
          dsimp only
          exact he
  | @table s t u w r k es hws hK hu hl hes ih =>
    intro root index current headers st hg hst hd
    rw [List.foldlM_cons] at hst
    obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hst
    obtain ⟨root₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
    dsimp only at hu₁ h₂
    have hA := tunderHeader_agrees (f := tdefine) (g := defineTable) (fun hg => tdefine_agrees _ hg) k hg
    rw [hu₁] at hA
    obtain ⟨rootT, indexT, hT, rfl, hgT⟩ := agrees_some hA
    have hpath := underHeader_path (fun h => defineTable_path h) hu₁
    have hple := pathDepth_le k (absM rootT)
    have hmono := foldlM_step_mono (TableGood.wf hgT) h₂
    try dsimp only at hmono
    obtain ⟨root', index', he, hr, hg'⟩ := ih hgT h₂ hd
    refine ⟨root', index', ?_, hr, hg'⟩
    obtain ⟨c', s', rfl⟩ := cons_of_ws hws
    rw [exprs.eq_2]
    split
    · rename_i t₂ hw
      rw [hws] at hw
      cases hw
      exact absurd rfl hK.not_bracket
    · rename_i t₂ hn hw
      rw [hws] at hw
      cases hw
      obtain ⟨ns, hr', hkl, hns⟩ := keyLoop_complete hK (n := d - 1) (by omega) (ws t)
        (Nat.le_refl _) []
      simp only [List.reverse_nil, List.nil_append] at hkl
      rw [hkl]
      dsimp only
      split
      · rename_i w' hu'
        rw [hu] at hu'
        cases hu'
        split
        · rename_i hl'
          rw [hl] at hl'
          cases hl'
        · rename_i r' hl'
          rw [hl] at hl'
          cases hl'
          rw [hns, hT]
          dsimp only
          rw [ite_eq_left (by rw [tpathDepth_eq k hgT]; omega)]
          exact he
      · rename_i hn
        exact absurd hu (hn w)
    · rename_i hn1 hn2
      exact absurd hws (hn2 t)
  | @arrayTable s t u w r k es hws hK hu hl hes ih =>
    intro root index current headers st hg hst hd
    rw [List.foldlM_cons] at hst
    obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hst
    obtain ⟨root₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
    dsimp only at hu₁ h₂
    have hA := tunderHeader_agrees (f := tappend) (g := appendTable) (fun hg => tappend_agrees _ hg) k hg
    rw [hu₁] at hA
    obtain ⟨rootT, indexT, hT, rfl, hgT⟩ := agrees_some hA
    have hpath := underHeader_path (fun h => appendTable_path h) hu₁
    have hple := pathDepth_le k (absM rootT)
    have hmono := foldlM_step_mono (TableGood.wf hgT) h₂
    try dsimp only at hmono
    obtain ⟨root', index', he, hr, hg'⟩ := ih hgT h₂ hd
    refine ⟨root', index', ?_, hr, hg'⟩
    obtain ⟨c', s', rfl⟩ := cons_of_ws hws
    rw [exprs.eq_2]
    split
    · rename_i t₂ hw
      rw [hws] at hw
      cases hw
      obtain ⟨ns, hr', hkl, hns⟩ := keyLoop_complete hK (n := d - 1) (by omega) (ws t)
        (Nat.le_refl _) []
      simp only [List.reverse_nil, List.nil_append] at hkl
      rw [hkl]
      dsimp only
      split
      · rename_i w' hu'
        rw [hu] at hu'
        cases hu'
        split
        · rename_i hl'
          rw [hl] at hl'
          cases hl'
        · rename_i r' hl'
          rw [hl] at hl'
          cases hl'
          rw [hns, hT]
          dsimp only
          rw [ite_eq_left (by rw [tpathDepth_eq k hgT]; omega)]
          exact he
      · rename_i hn
        exact absurd hu (hn w)
    · rename_i t₂ hn hw
      rw [hws] at hw
      cases hw
      exact (hn t rfl).elim
    · rename_i hn1 hn2
      exact absurd hws (hn1 t)

/-! ### Texts -/

theorem text_sound {d : Nat} {cs : List Char} {v : Value} (h : text d cs = .ok v) : Text cs v ∧ v.depth ≤ d := by
  unfold text at h
  split at h
  · cases h
  · rename_i root index he
    obtain ⟨es, st, hes, hst, hroot, -⟩ := exprs_sound he TableGood.empty
    dsimp only at h
    split at h
    · rename_i hd
      cases h
      refine ⟨⟨es, hes, ?_⟩, by rw [← depthF_eq]; exact hd⟩
      have hst' : es.foldlM State.step ⟨[], [], 0⟩ = some st := hst
      rw [build, hst', Option.map_some, hroot, sortedF_eq, toValue_abs, abs_table]
    · cases h

theorem text_complete {d : Nat} {cs : List Char} {v : Value} (h : Text cs v) (hd : v.depth ≤ d) :
    text d cs = .ok v := by
  obtain ⟨es, hes, hb⟩ := h
  obtain ⟨st, hst, rfl⟩ := build_some hb
  have hd' : tableDepth st.root + 1 ≤ d := by
    rw [depth_sorted, depth_table] at hd
    exact hd
  obtain ⟨root, index, he, hroot, -⟩ := exprs_complete hes TableGood.empty hst hd'
  have hv : sortedF (Tree.toValue (.table .header root index)) = (Node.table .header st.root).toValue.sorted := by
    rw [sortedF_eq, toValue_abs, abs_table, hroot]
  unfold text
  rw [he]
  dsimp only
  rw [hv, ite_eq_left (by rw [depthF_eq]; exact hd)]

/-- Bytes read as a value exactly when they are the UTF-8 encoding of a TOML text that holds it, no deeper than the
bound. -/
theorem read_text (maxDepth : Nat) (b : ByteArray) (v : Value) :
    read maxDepth b = .ok v ↔ Holds b v ∧ v.depth ≤ maxDepth := by
  unfold read
  constructor
  · intro h
    split at h
    · rename_i s hs
      split at h
      · rename_i v' hv
        cases h
        obtain ⟨ht, hd⟩ := text_sound hv
        exact ⟨⟨s, hs, ht⟩, hd⟩
      · cases h
    · cases h
  · rintro ⟨⟨s, hs, ht⟩, hd⟩
    rw [hs]
    dsimp only
    rw [text_complete ht hd]

/-! ### Kills of read_text -/

/-- A TOML text holds only tables, so none holds the integer 1, which JSON's `1` holds. -/
theorem not_holds_integer (b : ByteArray) (n : Int) : ¬ Holds b (.integer n) := by
  rintro ⟨s, -, ht⟩
  obtain ⟨⟨ms, hms⟩, -⟩ := ht.clean
  cases hms

/-- read_text rejects a reader that reads everything as the empty table, which is deeper than the bound 0. -/
theorem read_text_rejects_empty : kill% read_text (read := fun _ _ => .ok (.table #[])) := by
  intro h
  have := ((h 0 ByteArray.empty (.table #[])).mp rfl).2
  exact absurd this (by decide)

/-- read_text rejects ExactJSON's reader of JSON, which reads `1` as an integer, which no TOML text holds. -/
theorem read_text_rejects_json : kill% read_text (read := Value.read) := by
  intro h
  exact not_holds_integer _ _ ((h 0 ⟨#[49]⟩ (.integer 1)).mp (read_one 0)).1

end ExactJSON.TOML

end
