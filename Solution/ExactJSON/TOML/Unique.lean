module

public import Solution.ExactJSON.TOML.ReadLaws

/-!
The relations of `ExactTOML.Grammar` are functional: from a given input, each holds at most one value and leaves at
most one rest. For keys, values, the values of arrays and key/value pairs, this follows from the reader, which finds
the one that holds under a bound past both. For the key/value pairs of inline tables and for expressions, it follows
by induction, as at most one of their alternatives applies at each point. So a text holds at most one table.
-/

public section

namespace ExactJSON.TOML

/-- A key has at most one list of names and leaves one rest. -/
theorem Key.unique {s r r' : List Char} {ks ks' : List String} (h : Key s ks r) (h' : Key s ks' r') :
    ks = ks' ∧ r = r' := by
  have hn₁ := Nat.le_max_left ks.length ks'.length
  have hn₂ := Nat.le_max_right ks.length ks'.length
  obtain ⟨ns, hr, e, hns⟩ := Model.keyLoop_complete h hn₁ s (Nat.le_refl _) []
  obtain ⟨ns', hr', e', hns'⟩ := Model.keyLoop_complete h' hn₂ s (Nat.le_refl _) []
  rw [e] at e'
  simp only [List.reverse_nil, List.nil_append, Except.ok.injEq, Prod.mk.injEq, Subtype.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  exact ⟨hns.symm.trans hns', rfl⟩

/-- A value holds at most one value and leaves one rest. -/
theorem Val.unique {s r r' : List Char} {v v' : Value} (h : Val s v r) (h' : Val s v' r') : v = v' ∧ r = r' := by
  obtain ⟨hr, e⟩ := Model.val_complete h (Nat.le_max_left v.depth v'.depth) s (Nat.le_refl _)
  obtain ⟨hr', e'⟩ := Model.val_complete h' (Nat.le_max_right v.depth v'.depth) s (Nat.le_refl _)
  rw [e] at e'
  simp only [Except.ok.injEq, Prod.mk.injEq, Subtype.mk.injEq] at e'
  exact e'

/-- The values of an array hold at most one list of values and leave one rest. -/
theorem Values.unique {s r r' : List Char} {xs xs' : List Value} (h : Values s xs r) (h' : Values s xs' r') :
    xs = xs' ∧ r = r' := by
  have hd₁ : ∀ x ∈ xs, x.depth ≤ max (itemsDepth xs) (itemsDepth xs') :=
    fun _ hx => Nat.le_trans (le_itemsDepth hx) (Nat.le_max_left ..)
  have hd₂ : ∀ x ∈ xs', x.depth ≤ max (itemsDepth xs) (itemsDepth xs') :=
    fun _ hx => Nat.le_trans (le_itemsDepth hx) (Nat.le_max_right ..)
  obtain ⟨hr, e⟩ := Model.values_complete h hd₁ s (Nat.le_refl _) []
  obtain ⟨hr', e'⟩ := Model.values_complete h' hd₂ s (Nat.le_refl _) []
  rw [e] at e'
  simp only [List.reverse_nil, List.nil_append, Except.ok.injEq, Prod.mk.injEq, Subtype.mk.injEq] at e'
  exact e'

/-- A key/value pair holds at most one key and value and leaves one rest. -/
theorem KeyVal.unique {s r r' : List Char} {kv kv' : List String × Value} (h : KeyVal s kv r)
    (h' : KeyVal s kv' r') : kv = kv' ∧ r = r' := by
  obtain ⟨k, v⟩ := kv
  obtain ⟨k', v'⟩ := kv'
  have hd₁ := Nat.le_max_left (k.length + v.depth) (k'.length + v'.depth)
  have hd₂ := Nat.le_max_right (k.length + v.depth) (k'.length + v'.depth)
  obtain ⟨ps, hr, e, hps⟩ := Model.keyVal_complete h hd₁
  obtain ⟨ps', hr', e', hps'⟩ := Model.keyVal_complete h' hd₂
  rw [e] at e'
  simp only [Except.ok.injEq, Prod.mk.injEq, Subtype.mk.injEq] at e'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e'
  exact ⟨by rw [← hps, ← hps'], rfl⟩

/-- The key/value pairs of an inline table hold at most one list of pairs and leave one rest. -/
theorem KeyVals.unique : ∀ {s r r' : List Char} {kvs kvs' : List (List String × Value)},
    KeyVals s kvs r → KeyVals s kvs' r' → kvs = kvs' ∧ r = r'
  | _, _, _, _, _, .nil, h' => by
    cases h' with
    | nil => exact ⟨rfl, rfl⟩
    | last hkv _ => exact absurd rfl hkv.not_close
    | cons hkv _ _ => exact absurd rfl hkv.not_close
  | _, _, _, _, _, .last hkv hw, h' => by
    cases h' with
    | nil => exact absurd rfl hkv.not_close
    | last hkv' hw' =>
      obtain ⟨rfl, rfl⟩ := hkv.unique hkv'
      rw [hw] at hw'
      obtain ⟨-, rfl⟩ := List.cons.inj hw'
      exact ⟨rfl, rfl⟩
    | cons hkv' hw' _ =>
      obtain ⟨rfl, rfl⟩ := hkv.unique hkv'
      rw [hw] at hw'
      exact absurd (List.cons.inj hw').1 (by decide)
  | _, _, _, _, _, .cons hkv hw hkvs, h' => by
    have ih := fun {kvs'' : List (List String × Value)} {r'' : List Char} (h'' : KeyVals _ kvs'' r'') =>
      KeyVals.unique hkvs h''
    cases h' with
    | nil => exact absurd rfl hkv.not_close
    | last hkv' hw' =>
      obtain ⟨rfl, rfl⟩ := hkv.unique hkv'
      rw [hw] at hw'
      exact absurd (List.cons.inj hw').1 (by decide)
    | cons hkv' hw' hkvs' =>
      obtain ⟨rfl, rfl⟩ := hkv.unique hkv'
      rw [hw] at hw'
      obtain ⟨-, rfl⟩ := List.cons.inj hw'
      obtain ⟨rfl, rfl⟩ := ih hkvs'
      exact ⟨rfl, rfl⟩

/-- A key/value pair after white space starts no blank or comment line. -/
theorem keyVal_not_blank {s t r : List Char} {kv : List String × Value} (hkv : KeyVal (ws s) kv t)
    (he : endOfLine? s = some r) : False := by
  obtain ⟨c, u, hc, hk⟩ := hkv.head
  rw [endOfLine?_none hc (hk.ne (by simp)) (hk.ne (by simp)) (hk.ne (by simp))] at he
  cases he

/-- A key/value pair after white space starts no header. -/
theorem keyVal_not_bracket {s t r : List Char} {kv : List String × Value} (hkv : KeyVal (ws s) kv r)
    (hw : ws s = '[' :: t) : False := by
  obtain ⟨c, u, hc, hk⟩ := hkv.head
  rw [hw] at hc
  obtain ⟨rfl, -⟩ := List.cons.inj hc
  exact hk.ne (by simp) rfl

/-- The expressions of a text are one list. -/
theorem Expressions.unique {s : List Char} {es es' : List Expression} (h : Expressions s es)
    (h' : Expressions s es') : es = es' := by
  induction h generalizing es' with
  | nil =>
    cases h' with
    | nil => rfl
    | blank hne _ _ => exact absurd rfl hne
    | keyval hkv _ _ =>
      obtain ⟨c, u, hc, -⟩ := hkv.head
      cases hc
    | table hw _ _ _ _ => cases hw
    | arrayTable hw _ _ _ _ => cases hw
  | blank hne he _ ih =>
    cases h' with
    | nil => exact absurd rfl hne
    | blank _ he' hes' =>
      rw [he] at he'
      cases he'
      exact ih hes'
    | keyval hkv _ _ => exact (keyVal_not_blank hkv he).elim
    | table hw _ _ _ _ => exact absurd hw (endOfLine?_bracket he)
    | arrayTable hw _ _ _ _ => exact absurd hw (endOfLine?_bracket he)
  | keyval hkv he _ ih =>
    cases h' with
    | nil =>
      obtain ⟨c, u, hc, -⟩ := hkv.head
      cases hc
    | blank _ he' _ => exact (keyVal_not_blank hkv he').elim
    | keyval hkv' he' hes' =>
      obtain ⟨hkv_eq, rfl⟩ := hkv.unique hkv'
      cases hkv_eq
      rw [he] at he'
      cases he'
      rw [ih hes']
    | table hw _ _ _ _ => exact (keyVal_not_bracket hkv hw).elim
    | arrayTable hw _ _ _ _ => exact (keyVal_not_bracket hkv hw).elim
  | table hw hk hu he _ ih =>
    cases h' with
    | nil => cases hw
    | blank _ he' _ => exact absurd hw (endOfLine?_bracket he')
    | keyval hkv' _ _ => exact (keyVal_not_bracket hkv' hw).elim
    | table hw' hk' hu' he' hes' =>
      rw [hw] at hw'
      obtain ⟨-, rfl⟩ := List.cons.inj hw'
      obtain ⟨rfl, rfl⟩ := hk.unique hk'
      rw [hu] at hu'
      obtain ⟨-, rfl⟩ := List.cons.inj hu'
      rw [he] at he'
      cases he'
      rw [ih hes']
    | arrayTable hw' _ _ _ _ =>
      rw [hw] at hw'
      obtain ⟨-, rfl⟩ := List.cons.inj hw'
      exact absurd rfl (Key.not_bracket hk)
  | arrayTable hw hk hu he _ ih =>
    cases h' with
    | nil => cases hw
    | blank _ he' _ => exact absurd hw (endOfLine?_bracket he')
    | keyval hkv' _ _ => exact (keyVal_not_bracket hkv' hw).elim
    | table hw' hk' _ _ _ =>
      rw [hw] at hw'
      obtain ⟨-, rfl⟩ := List.cons.inj hw'
      exact absurd rfl (Key.not_bracket hk')
    | arrayTable hw' hk' hu' he' hes' =>
      rw [hw] at hw'
      obtain ⟨-, hw''⟩ := List.cons.inj hw'
      obtain ⟨-, rfl⟩ := List.cons.inj hw''
      obtain ⟨rfl, rfl⟩ := hk.unique hk'
      rw [hu] at hu'
      obtain ⟨-, hu''⟩ := List.cons.inj hu'
      obtain ⟨-, rfl⟩ := List.cons.inj hu''
      rw [he] at he'
      cases he'
      rw [ih hes']

/-- A TOML text holds at most one table. -/
theorem Text.unique {cs : List Char} {v v' : Value} (h : Text cs v) (h' : Text cs v') : v = v' := by
  have e := Model.text_complete h (Nat.le_max_left v.depth v'.depth)
  have e' := Model.text_complete h' (Nat.le_max_right v.depth v'.depth)
  rw [e] at e'
  cases e'
  rfl

/-- Bytes hold at most one table. -/
theorem Holds.unique {b : ByteArray} {v v' : Value} (h : Holds b v) (h' : Holds b v') : v = v' := by
  obtain ⟨s, hs, ht⟩ := h
  obtain ⟨s', hs', ht'⟩ := h'
  rw [hs] at hs'
  cases hs'
  exact ht.unique ht'

end ExactJSON.TOML

end
