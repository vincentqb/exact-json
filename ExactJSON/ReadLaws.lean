module

public import ExactJSON.Read
public import ExactJSON.SpecRender
public import ExactJSON.Write
public import ExactJSON.TextSound
public import ExactJSON.TextComplete
public import ExactJSON.GrammarLaws
meta import ExactJSON.Kill

public section

namespace ExactJSON

theorem Rfc8259.read?_iff_text (s : String) (v : Value) : Rfc8259.read? s = some v ↔ Rfc8259.Text s.toList v :=
  ⟨fun h => Rfc8259.text_iff_strict.mpr (Rfc8259.read_sound s v h),
    fun h => Rfc8259.read_complete s v (Rfc8259.text_iff_strict.mp h)⟩

universe u v w

private theorem splitLines_sound : ∀ xs : List UInt8,
    xs = ((splitLines xs).1.map (· ++ [10])).flatten ++ (splitLines xs).2 ∧
      (∀ l ∈ (splitLines xs).1, 10 ∉ l) ∧ 10 ∉ (splitLines xs).2
  | [] => by simp [splitLines]
  | x :: xs => by
    obtain ⟨h1, h2, h3⟩ := splitLines_sound xs
    by_cases hx : x = 10
    · subst hx
      simp only [splitLines, ite_true]
      refine ⟨?_, ?_, h3⟩
      · conv => lhs; rw [h1]
        simp
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · simp
        · exact h2 l hl
    · simp only [splitLines, hx, ite_false]
      generalize hr : splitLines xs = r at h1 h2 h3
      obtain ⟨ls, rest⟩ := r
      cases ls with
      | nil =>
        simp only at h1 h2 h3 ⊢
        refine ⟨by rw [h1]; simp, by simp, ?_⟩
        intro hm
        rcases List.mem_cons.mp hm with h | h
        · exact hx h.symm
        · exact h3 h
      | cons l ls =>
        simp only at h1 h2 h3 ⊢
        refine ⟨by rw [h1]; simp, ?_, h3⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · intro h
          rcases List.mem_cons.mp h with h | h
          · exact hx h.symm
          · exact h2 l List.mem_cons_self h
        · exact h2 m (List.mem_cons_of_mem _ hm)

private theorem splitLines_rest : ∀ rest : List UInt8, 10 ∉ rest → splitLines rest = ([], rest)
  | [], _ => rfl
  | x :: rest, h => by
    have hx : x ≠ 10 := fun e => h (e ▸ List.mem_cons_self)
    simp only [splitLines, hx, ite_false, splitLines_rest rest (fun h' => h (List.mem_cons_of_mem _ h'))]

private theorem splitLines_line : ∀ (l t : List UInt8), 10 ∉ l →
    splitLines (l ++ 10 :: t) = (l :: (splitLines t).1, (splitLines t).2)
  | [], t, _ => by simp [splitLines]
  | x :: l, t, h => by
    have hx : x ≠ 10 := fun e => h (e ▸ List.mem_cons_self)
    simp only [List.cons_append, splitLines, hx, ite_false,
      splitLines_line l t (fun h' => h (List.mem_cons_of_mem _ h'))]

theorem splitLines_framed : ∀ (lines : List (List UInt8)) (rest : List UInt8),
    (∀ l ∈ lines, 10 ∉ l) → 10 ∉ rest → splitLines ((lines.map (· ++ [10])).flatten ++ rest) = (lines, rest)
  | [], rest, _, hrest => by simpa using splitLines_rest rest hrest
  | l :: lines, rest, hl, hrest => by
    have := splitLines_line l ((lines.map (· ++ [10])).flatten ++ rest) (hl l List.mem_cons_self)
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append] at this ⊢
    rw [this, splitLines_framed lines rest (fun m hm => hl m (List.mem_cons_of_mem _ hm)) hrest]

private theorem mapM_zipIdx {ε : Type} {β : Type u} (f : ByteArray → Except ε β) :
    ∀ (ls : List (List UInt8)) (n : Nat) (ws : List β),
      (ls.zipIdx n).mapM (fun (l, i) => (f ⟨l.toArray⟩).mapError (LinesError.line i)) = .ok ws ↔
        (ls.map fun l => (⟨l.toArray⟩ : ByteArray)).mapM f = .ok ws
  | [], n, ws => by simp [pure, Except.pure]
  | x :: ls, n, ws => by
    simp only [List.zipIdx_cons, List.mapM_cons, List.map_cons]
    cases f ⟨x.toArray⟩ with
    | error e => simp [Except.mapError, bind, Except.bind]
    | ok v =>
      have ih := mapM_zipIdx f ls (n + 1)
      cases h1 : (ls.zipIdx (n + 1)).mapM (fun (l, i) => (f ⟨l.toArray⟩).mapError (LinesError.line i)) with
      | error e =>
        cases h2 : (ls.map fun l => (⟨l.toArray⟩ : ByteArray)).mapM f with
        | error e' => simp [Except.mapError, bind, Except.bind]
        | ok ws' => exact absurd ((ih ws').mpr h2) (by rw [h1]; simp)
      | ok ws' => simp [(ih ws').mp h1, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem readEachLine_ok {ε : Type} {β : Type u} (f : ByteArray → Except ε β) (b : ByteArray) (vs : Array β) :
    readEachLine f b = .ok vs ↔
      ∃ lines : List ByteArray, b.data.toList = (lines.map fun l => l.data.toList ++ [10]).flatten ∧
        (∀ l ∈ lines, 10 ∉ l.data.toList) ∧ lines.mapM f = .ok vs.toList := by
  unfold readEachLine
  constructor
  · intro h
    obtain ⟨hb, hl, -⟩ := splitLines_sound b.data.toList
    split at h
    · cases h
    · rename_i ws hws
      split at h
      · rename_i hr
        cases h
        refine ⟨(splitLines b.data.toList).1.map fun l => ⟨l.toArray⟩, ?_, ?_, ?_⟩
        · rw [hr, List.append_nil] at hb
          conv => lhs; rw [hb]
          simp [Function.comp_def]
        · intro l hm
          obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
          simpa using hl m hm'
        · rw [List.toList_toArray]
          exact (mapM_zipIdx f _ 0 ws).mp hws
      · cases h
  · rintro ⟨lines, hb, hlines, hmap⟩
    have hs : splitLines b.data.toList = (lines.map (·.data.toList), []) := by
      rw [hb, ← List.append_nil ((lines.map fun l => l.data.toList ++ [10]).flatten)]
      have := splitLines_framed (lines.map (·.data.toList)) [] (by simpa using hlines) (by simp)
      simpa [Function.comp_def] using this
    have hm : ((splitLines b.data.toList).1.zipIdx).mapM
        (fun (l, i) => (f ⟨l.toArray⟩).mapError (LinesError.line i)) = .ok vs.toList := by
      rw [hs, mapM_zipIdx]
      have : (lines.map (·.data.toList)).map (fun l => (⟨l.toArray⟩ : ByteArray)) = lines := by
        rw [List.map_map]
        conv => rhs; rw [← List.map_id lines]
        rfl
      rw [this]
      exact hmap
    rw [hm, hs]
    simp

end ExactJSON
