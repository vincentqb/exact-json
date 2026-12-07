module

public import ExactJSON.Read
public import ExactJSON.Utf8Laws
public import ExactJSON.ScannerLaws
public import ExactJSON.SpelledLaws
public import ExactJSON.ReadLaws
meta import ExactJSON.Kill

public section

namespace ExactJSON

private theorem utf8_step_pending {u u' : Utf8.State} {x : UInt8} (h : Utf8.step u x = some (u', none)) :
    u' ≠ .idle := by
  cases u with
  | idle =>
    simp only [Utf8.step] at h
    split at h
    · cases h
    · cases hl : Utf8.lead x.toNat with
      | none => rw [hl] at h; cases h
      | some t => rw [hl] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; nofun
  | pending bytes lo hi r =>
    simp only [Utf8.step] at h
    split at h
    · split at h
      · split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; nofun
      · cases h
    · cases h

private theorem utf8_step_char {u u' : Utf8.State} {x : UInt8} {c : Char} (h : Utf8.step u x = some (u', some c)) :
    u' = .idle := by
  cases u with
  | idle =>
    simp only [Utf8.step] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    · cases hl : Utf8.lead x.toNat with
      | none => rw [hl] at h; cases h
      | some t => rw [hl] at h; simp at h
  | pending bytes lo hi r =>
    simp only [Utf8.step] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
        · simp at h
      · cases h
    · cases h

private theorem Reader.step_error {r : Reader} {x : UInt8} {e : ReadError} (h : Reader.step r x = .error e) :
    e.offset = r.offset := by
  unfold Reader.step at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · cases h; rfl
  · split at h
    · cases h
    · cases h; rfl

private theorem state_allows {p : List UInt8} {cs : List Char} {u : Utf8.State} (h : Utf8.decode p = some (cs, u))
    (hu : u ≠ .idle) (s : Scan.State) : s.allows u = true ↔ ∃ c, u.Allows c ∧ (Scan.step s c).isSome = true := by
  cases u with
  | idle => exact absurd rfl hu
  | pending bytes lo hi r =>
    simp only [Scan.State.allows]
    rw [Scan.stepRange_iff s (Utf8.pending_low h)]
    constructor
    · rintro ⟨c, h1, h2, hs⟩
      exact ⟨c, (Utf8.allows_range h c).mpr ⟨h1, h2⟩, hs⟩
    · rintro ⟨c, hc, hs⟩
      obtain ⟨h1, h2⟩ := (Utf8.allows_range h c).mp hc
      exact ⟨c, h1, h2, hs⟩

private def Covers (sp : Spelling) (d : Nat) (p : List UInt8) (r : Reader) : Prop :=
  ∃ cs u s, Utf8.decode p = some (cs, u) ∧ Scan.run (Scan.start sp d) cs = some s ∧ s.allows u = true ∧
    r = ⟨p.length, u, s⟩

private theorem run_append_char (st : Scan.State) (cs : List Char) (c : Char) :
    Scan.run st (cs ++ [c]) = (Scan.run st cs).bind (Scan.step · c) := by
  unfold Scan.run
  rw [List.foldlM_append]
  cases h : List.foldlM Scan.step st cs with
  | none => rfl
  | some t => simp [List.foldlM_cons, List.foldlM_nil]

private theorem bytes_snoc {q : List UInt8} {x : UInt8} {cs₀ : List Char} {u₀ u₁ : Utf8.State}
    (hq : Utf8.decode q = some (cs₀, u₀)) (hu : Utf8.step u₀ x = some (u₁, none)) : u₁.bytes = u₀.bytes ++ [x] := by
  have e₀ := Utf8.decode_eq hq
  have e₁ := Utf8.decode_eq (p := q ++ [x]) (cs := cs₀) (st := u₁)
    (by rw [Utf8.decode_append, hq]; simp [Utf8.push, hu])
  rw [e₀, List.append_assoc] at e₁
  exact (List.append_cancel_left e₁).symm

private theorem covers_prefix {sp : Spelling} {d : Nat} {q : List UInt8} {x : UInt8} {r' : Reader}
    (h : Covers sp d (q ++ [x]) r') : ∃ r, Covers sp d q r := by
  obtain ⟨cs, u, s, hd, hs, hw, -⟩ := h
  rw [Utf8.decode_append] at hd
  cases hq : Utf8.decode q with
  | none => rw [hq] at hd; cases hd
  | some t =>
    obtain ⟨cs₀, u₀⟩ := t
    rw [hq] at hd
    simp only [Utf8.push] at hd
    cases hu : Utf8.step u₀ x with
    | none => rw [hu] at hd; cases hd
    | some t =>
      obtain ⟨u₁, oc⟩ := t
      rw [hu] at hd
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      cases oc with
      | none =>
        simp only [Option.toList, List.append_nil] at hs
        refine ⟨_, cs₀, u₀, s, hq, hs, ?_, rfl⟩
        by_cases h₀ : u₀ = .idle
        · subst h₀; rfl
        · have hp := utf8_step_pending hu
          have hd₁ : Utf8.decode (q ++ [x]) = some (cs₀, u₁) := by rw [Utf8.decode_append, hq]; simp [Utf8.push, hu]
          obtain ⟨c, hc, hsc⟩ := (state_allows hd₁ hp s).mp hw
          refine (state_allows hq h₀ s).mpr ⟨c, ?_, hsc⟩
          obtain ⟨t, ht⟩ := hc
          exact ⟨x :: t, by rw [← ht, bytes_snoc hq hu]; simp⟩
      | some c =>
        simp only [Option.toList] at hs
        rw [run_append_char] at hs
        cases hs₀ : Scan.run (Scan.start sp d) cs₀ with
        | none => rw [hs₀] at hs; cases hs
        | some s₀ =>
          rw [hs₀] at hs
          refine ⟨_, cs₀, u₀, s₀, hq, hs₀, ?_, rfl⟩
          by_cases h₀ : u₀ = .idle
          · subst h₀; rfl
          · have hidle := utf8_step_char hu
            have hall : u₀.Allows c := by
              have e₀ := Utf8.decode_eq hq
              have e₁ := Utf8.decode_eq (p := q ++ [x]) (cs := cs₀ ++ [c]) (st := u₁)
                (by rw [Utf8.decode_append, hq]; simp [Utf8.push, hu])
              rw [hidle] at e₁
              rw [e₀, Utf8.encode_append, Utf8.encode_cons, Utf8.encode_nil] at e₁
              simp only [Utf8.State.bytes, List.append_nil, List.append_assoc, List.append_cancel_left_eq] at e₁
              exact ⟨[x], e₁⟩
            simp only [Option.bind_some] at hs
            exact (state_allows hq h₀ s₀).mpr ⟨c, hall, by rw [hs]; rfl⟩

private theorem foldlM_snoc (sp : Spelling) (d : Nat) (q : List UInt8) (x : UInt8) :
    (q ++ [x]).foldlM Reader.step (Reader.start sp d) = q.foldlM Reader.step (Reader.start sp d) >>= (Reader.step · x) := by
  rw [List.foldlM_append]
  cases q.foldlM Reader.step (Reader.start sp d) with
  | error e => rfl
  | ok r => simp [List.foldlM_cons, List.foldlM_nil]

private theorem covers_snoc {sp : Spelling} {d : Nat} {q : List UInt8} {x : UInt8} {r₀ r : Reader}
    (h₀ : Covers sp d q r₀) : Reader.step r₀ x = .ok r ↔ Covers sp d (q ++ [x]) r := by
  obtain ⟨cs₀, u₀, s₀, hq, hs₀, hw₀, rfl⟩ := h₀
  have hd : Utf8.decode (q ++ [x]) = (Utf8.step u₀ x).map fun t => (cs₀ ++ t.2.toList, t.1) := by
    rw [Utf8.decode_append, hq]; rfl
  have hlen : (q ++ [x]).length = q.length + 1 := by simp
  unfold Reader.step
  dsimp only
  cases hu : Utf8.step u₀ x with
  | none =>
    rw [hu] at hd
    simp only [Option.map_none] at hd
    simp only [reduceCtorEq, false_iff]
    rintro ⟨cs, u, s, h, -⟩
    rw [hd] at h
    cases h
  | some t =>
    obtain ⟨u₁, oc⟩ := t
    rw [hu] at hd
    simp only [Option.map_some] at hd
    cases oc with
    | none =>
      have hp := utf8_step_pending hu
      simp only [Option.toList, List.append_nil] at hd
      dsimp only
      constructor
      · intro h
        split at h
        · rename_i hw
          cases h
          exact ⟨cs₀, u₁, s₀, hd, hs₀, hw, by rw [hlen]⟩
        · cases h
      · rintro ⟨cs, u, s, h, hs, hw, rfl⟩
        rw [hd] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hs₀, Option.some.injEq] at hs
        subst hs
        simp only [hw, ite_true, hlen]
    | some c =>
      have hi := utf8_step_char hu
      subst hi
      simp only [Option.toList] at hd
      dsimp only
      constructor
      · intro h
        cases hc : Scan.step s₀ c with
        | none => rw [hc] at h; cases h
        | some s₁ =>
          rw [hc] at h
          cases h
          exact ⟨cs₀ ++ [c], .idle, s₁, hd, by rw [run_append_char, hs₀, Option.bind_some]; exact hc, rfl,
            by rw [hlen]⟩
      · rintro ⟨cs, u, s, h, hs, -, rfl⟩
        rw [hd] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [run_append_char, hs₀, Option.bind_some] at hs
        simp only [hs, hlen]

private theorem fold_covers (sp : Spelling) (d : Nat) (p : List UInt8) (r : Reader) :
    p.foldlM Reader.step (Reader.start sp d) = .ok r ↔ Covers sp d p r := by
  suffices ∀ l : List UInt8, ∀ r, l.reverse.foldlM Reader.step (Reader.start sp d) = .ok r ↔ Covers sp d l.reverse r by
    simpa using this p.reverse r
  intro l
  induction l with
  | nil =>
    intro r
    simp only [List.reverse_nil, List.foldlM_nil]
    constructor
    · intro h
      cases h
      exact ⟨[], .idle, Scan.start sp d, rfl, rfl, rfl, rfl⟩
    · rintro ⟨cs, u, s, h, hs, -, rfl⟩
      simp only [Utf8.decode_nil, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Scan.run, List.foldlM_nil] at hs
      cases hs
      rfl
  | cons x l ih =>
    intro r
    rw [List.reverse_cons, foldlM_snoc]
    cases hq : l.reverse.foldlM Reader.step (Reader.start sp d) with
    | error e =>
      simp only [bind, Except.bind, reduceCtorEq, false_iff]
      intro hc
      obtain ⟨r₀, h₀⟩ := covers_prefix hc
      rw [← ih r₀, hq] at h₀
      cases h₀
    | ok r₀ =>
      exact covers_snoc ((ih r₀).mp hq)

private theorem string_eq_ofList (s : String) : s = String.ofList s.toList := by simp

private theorem spells_iff (sp : Spelling) (b : ByteArray) (v : Value) :
    sp.Spells b v ↔ ∃ cs, String.fromUTF8? b = some (String.ofList cs) ∧ Spelled.Text sp cs v := by
  cases sp with
  | any =>
    simp only [Spelling.Spells, Holds, Spelled.text_any]
    constructor
    · rintro ⟨s, hs, ht⟩
      exact ⟨s.toList, by rw [← string_eq_ofList]; exact hs, ht⟩
    · rintro ⟨cs, hs, ht⟩
      exact ⟨_, hs, by simpa using ht⟩
  | canonical =>
    simp only [Spelling.Spells, Spelled.text_canonical]
    constructor
    · rintro ⟨hv, rfl⟩
      refine ⟨(write v).toList, ?_, hv, rfl⟩
      rw [← string_eq_ofList, Utf8.fromUTF8?_eq_some_iff]
      exact Utf8.toList_toUTF8 _
    · rintro ⟨cs, hs, hv, rfl⟩
      refine ⟨hv, ?_⟩
      rw [← string_eq_ofList, Utf8.fromUTF8?_eq_some_iff] at hs
      apply ByteArray.ext
      apply Array.ext'
      rw [hs, ← Utf8.toList_toUTF8]

private theorem begins_iff (sp : Spelling) (d : Nat) (p : ByteArray) :
    sp.Begins d p ↔
      ∃ cs u s, Utf8.decode p.data.toList = some (cs, u) ∧ Scan.run (Scan.start sp d) cs = some s ∧
        s.allows u = true := by
  simp only [Spelling.Begins, spells_iff]
  constructor
  · rintro ⟨rest, v, ⟨cs', hstr, htext⟩, hdepth⟩
    obtain ⟨⟨cs, u⟩, hdec⟩ : ∃ t, Utf8.decode p.data.toList = some t :=
      Option.isSome_iff_exists.mp ((Utf8.decode_isSome_iff_fromUTF8 p).mpr ⟨rest, _, hstr⟩)
    have e₂ := Utf8.fromUTF8?_eq_some_iff.mp hstr
    rw [String.toList_ofList, ByteArray.data_append, Array.toList_append, Utf8.decode_eq hdec, List.append_assoc] at e₂
    obtain ⟨more, rfl, -⟩ := Utf8.encode_append_inj e₂
    have hext := (Utf8.decode_extend_fromUTF8 hdec more).mp ⟨rest, hstr⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((Scan.alive_run sp d cs).mpr ⟨more, v, htext, hdepth⟩)
    refine ⟨cs, u, s, hdec, hs, ?_⟩
    by_cases hu : u = .idle
    · subst hu; rfl
    · rcases hext with ⟨-, h⟩ | ⟨c, more', rfl, hc⟩
      · exact absurd h hu
      · have halive := (Scan.alive_run sp d (cs ++ [c])).mpr ⟨more', v, by simpa using htext, hdepth⟩
        rw [run_append_char, hs, Option.bind_some] at halive
        exact (state_allows hdec hu s).mpr ⟨c, hc, halive⟩
  · rintro ⟨cs, u, s, hdec, hs, hw⟩
    by_cases hu : u = .idle
    · subst hu
      obtain ⟨more, v, htext, hdepth⟩ := (Scan.alive_run sp d cs).mp (by rw [hs]; rfl)
      obtain ⟨rest, hrest⟩ := (Utf8.decode_extend_fromUTF8 hdec more).mpr (by
        cases more with
        | nil => exact .inl ⟨rfl, rfl⟩
        | cons c more' => exact .inr ⟨c, more', rfl, List.nil_prefix⟩)
      exact ⟨rest, v, ⟨_, hrest, htext⟩, hdepth⟩
    · obtain ⟨c, hc, hstep⟩ := (state_allows hdec hu s).mp hw
      obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp hstep
      have hrun : Scan.run (Scan.start sp d) (cs ++ [c]) = some s' := by
        rw [run_append_char, hs, Option.bind_some, hs']
      obtain ⟨more, v, htext, hdepth⟩ := (Scan.alive_run sp d (cs ++ [c])).mp (by rw [hrun]; rfl)
      obtain ⟨rest, hrest⟩ := (Utf8.decode_extend_fromUTF8 hdec (c :: more)).mpr (.inr ⟨c, more, rfl, hc⟩)
      exact ⟨rest, v, ⟨_, hrest, by simpa using htext⟩, hdepth⟩

private theorem read_begins_reader (sp : Spelling) (maxDepth : Nat) (p : ByteArray) :
    (∃ r, p.foldlM Reader.step (Reader.start sp maxDepth) = .ok r) ↔ sp.Begins maxDepth p := by
  rw [begins_iff]
  simp only [byteArray_foldlM, fold_covers, Covers]
  constructor
  · rintro ⟨r, cs, u, s, h₁, h₂, h₃, -⟩
    exact ⟨cs, u, s, h₁, h₂, h₃⟩
  · rintro ⟨cs, u, s, h₁, h₂, h₃⟩
    exact ⟨_, cs, u, s, h₁, h₂, h₃, rfl⟩

theorem read_begins (maxDepth : Nat) (p : ByteArray) :
    (∃ r, p.foldlM (Value.reader maxDepth).step (Value.reader maxDepth).start = .ok r) ↔ Begins maxDepth p :=
  read_begins_reader .any maxDepth p

private theorem fold_error (sp : Spelling) (d : Nat) (p : List UInt8) (e : ReadError)
    (h : p.foldlM Reader.step (Reader.start sp d) = .error e) :
    e.offset < p.length ∧ (∃ r, (p.take e.offset).foldlM Reader.step (Reader.start sp d) = .ok r) ∧
      ¬ ∃ r, (p.take (e.offset + 1)).foldlM Reader.step (Reader.start sp d) = .ok r := by
  suffices ∀ l : List UInt8, l.reverse.foldlM Reader.step (Reader.start sp d) = .error e →
      e.offset < l.reverse.length ∧ (∃ r, (l.reverse.take e.offset).foldlM Reader.step (Reader.start sp d) = .ok r) ∧
        ¬ ∃ r, (l.reverse.take (e.offset + 1)).foldlM Reader.step (Reader.start sp d) = .ok r by
    simpa using this p.reverse (by simpa using h)
  intro l
  induction l with
  | nil => intro h; cases h
  | cons x l ih =>
    intro h
    rw [List.reverse_cons, foldlM_snoc] at h
    cases hq : l.reverse.foldlM Reader.step (Reader.start sp d) with
    | error e' =>
      rw [hq] at h
      cases h
      obtain ⟨hlt, hok, hno⟩ := ih hq
      refine ⟨by simp only [List.reverse_cons, List.length_append, List.length_singleton]; omega, ?_, ?_⟩
      · rwa [List.reverse_cons, List.take_append_of_le_length (by omega)]
      · rwa [List.reverse_cons, List.take_append_of_le_length (by omega)]
    | ok r₀ =>
      rw [hq] at h
      have h' : Reader.step r₀ x = .error e := h
      have he := Reader.step_error h'
      obtain ⟨cs, u, s, -, -, -, rfl⟩ := (fold_covers sp d _ r₀).mp hq
      simp only at he
      refine ⟨by simp only [List.reverse_cons, List.length_append, List.length_singleton]; omega, ?_, ?_⟩
      · rw [List.reverse_cons, he, List.take_left' rfl]
        exact ⟨_, hq⟩
      · rw [List.reverse_cons, he, List.take_of_length_le (by simp)]
        rintro ⟨r, hr⟩
        rw [foldlM_snoc, hq] at hr
        change Reader.step _ x = _ at hr
        rw [h'] at hr
        cases hr

private theorem take_extract (b : ByteArray) (k : Nat) : (b.extract 0 k).data.toList = b.data.toList.take k := by
  simp [ByteArray.data_extract, List.extract_eq_take_drop]

private theorem refuses_in (sp : Spelling) (maxDepth : Nat) (b : ByteArray) (e : ReadError)
    (h : Value.readIn sp maxDepth b = .error e) :
    e.offset ≤ b.size ∧ sp.Begins maxDepth (b.extract 0 e.offset) ∧
      (e.offset < b.size → ¬ sp.Begins maxDepth (b.extract 0 (e.offset + 1))) := by
  have hsize : b.size = b.data.toList.length := (Array.length_toList (xs := b.data)).symm
  rw [Value.readIn_eq, byteArray_foldlM] at h
  cases hf : b.data.toList.foldlM Reader.step (Reader.start sp maxDepth) with
  | error e' =>
    rw [hf] at h
    cases h
    obtain ⟨hlt, hok, hno⟩ := fold_error _ _ _ _ hf
    refine ⟨by omega, ?_, fun _ => ?_⟩
    · rw [← read_begins_reader, byteArray_foldlM, take_extract]
      exact hok
    · rw [← read_begins_reader, byteArray_foldlM, take_extract]
      exact hno
  | ok r =>
    rw [hf] at h
    obtain ⟨cs, u, s, -, -, -, rfl⟩ := (fold_covers _ _ _ r).mp hf
    have he : e.offset = b.size := by
      have h' : Reader.finish ⟨b.data.toList.length, u, s⟩ = .error e := h
      unfold Reader.finish at h'
      simp only at h'
      split at h'
      · cases h'
      · cases h'
        exact hsize.symm
    refine ⟨by omega, ?_, fun hlt => absurd hlt (by omega)⟩
    rw [he, ByteArray.extract_zero_size, ← read_begins_reader, byteArray_foldlM]
    exact ⟨_, hf⟩

private theorem finish_ok {n : Nat} {u : Utf8.State} {s : Scan.State} {v : Value} :
    Reader.finish ⟨n, u, s⟩ = .ok v ↔ u = .idle ∧ Scan.finish s = some v := by
  unfold Reader.finish
  cases u with
  | pending => simp
  | idle =>
    cases Scan.finish s with
    | none => simp
    | some w => simp [eq_comm]

private theorem read_ok (sp : Spelling) (d : Nat) (b : ByteArray) (v : Value) :
    Value.readIn sp d b = .ok v ↔
      ∃ cs, Utf8.decode b.data.toList = some (cs, .idle) ∧
        ((Scan.run (Scan.start sp d) cs).bind Scan.finish) = some v := by
  rw [Value.readIn_eq, byteArray_foldlM]
  cases hf : b.data.toList.foldlM Reader.step (Reader.start sp d) with
  | error e =>
    simp only [bind, Except.bind, reduceCtorEq, false_iff, not_exists, not_and]
    intro cs hd hfin
    cases hs : Scan.run (Scan.start sp d) cs with
    | none => rw [hs] at hfin; cases hfin
    | some s =>
      have := (fold_covers sp d _ _).mpr ⟨cs, .idle, s, hd, hs, rfl, rfl⟩
      rw [hf] at this
      cases this
  | ok r =>
    obtain ⟨cs, u, s, hd, hs, -, rfl⟩ := (fold_covers _ _ _ r).mp hf
    change Reader.finish _ = _ ↔ _
    rw [finish_ok]
    constructor
    · rintro ⟨rfl, hfin⟩
      exact ⟨cs, hd, by rw [hs, Option.bind_some]; exact hfin⟩
    · rintro ⟨cs', hd', hfin⟩
      rw [hd] at hd'
      simp only [Option.some.injEq, Prod.mk.injEq] at hd'
      obtain ⟨rfl, rfl⟩ := hd'
      rw [hs, Option.bind_some] at hfin
      exact ⟨rfl, hfin⟩

private theorem decode_idle_iff (b : ByteArray) (cs : List Char) :
    Utf8.decode b.data.toList = some (cs, .idle) ↔ String.fromUTF8? b = some (String.ofList cs) := by
  constructor
  · intro h
    rw [Utf8.fromUTF8?_eq_some_iff, String.toList_ofList, Utf8.decode_eq h]
    simp [Utf8.State.bytes]
  · intro h
    rw [Utf8.fromUTF8?_eq_some_iff, String.toList_ofList] at h
    rw [h, Utf8.decode_encode]

private theorem spells_in (sp : Spelling) (maxDepth : Nat) (b : ByteArray) (v : Value) :
    Value.readIn sp maxDepth b = .ok v ↔ sp.Spells b v ∧ v.depth ≤ maxDepth := by
  rw [read_ok, spells_iff]
  simp only [Scan.finish_run, decode_idle_iff]
  constructor
  · rintro ⟨cs, hd, hs, hdepth⟩
    exact ⟨⟨cs, hd, hs⟩, hdepth⟩
  · rintro ⟨⟨cs, hd, hs⟩, hdepth⟩
    exact ⟨cs, hd, hs, hdepth⟩

theorem read_text (maxDepth : Nat) (b : ByteArray) (v : Value) :
    Value.read maxDepth b = .ok v ↔ Holds b v ∧ v.depth ≤ maxDepth :=
  spells_in .any maxDepth b v

theorem Holds.valid {b : ByteArray} {v : Value} (h : Holds b v) : v.Valid := by
  obtain ⟨_, -, ht⟩ := h
  exact ht.valid

theorem holds_render {v : Value} (hv : v.Valid) : Holds v.render.toUTF8 v :=
  ⟨v.render, Utf8.fromUTF8?_eq_some_iff.mpr (Utf8.toList_toUTF8 _),
    (Rfc8259.read?_iff_text _ _).mp (read?_render_of_valid hv)⟩

theorem read_canonical (maxDepth : Nat) (b : ByteArray) :
    (∃ v, Value.read maxDepth b = .ok v ∧ (Value.render v).toUTF8 = b) ↔
      ∃ v, v.Valid ∧ v.depth ≤ maxDepth ∧ b = (write v).toUTF8 := by
  constructor
  · rintro ⟨v, hr, rfl⟩
    obtain ⟨hh, hd⟩ := (read_text maxDepth _ v).mp hr
    exact ⟨v, hh.valid, hd, by rw [Value.render_eq_write]⟩
  · rintro ⟨v, hv, hd, rfl⟩
    rw [← Value.render_eq_write]
    exact ⟨v, (read_text maxDepth _ v).mpr ⟨holds_render hv, hd⟩, rfl⟩

theorem readCanonical_ok (maxDepth : Nat) (b : ByteArray) (v : Value) :
    Value.readCanonical maxDepth b = .ok v ↔ Value.read maxDepth b = .ok v ∧ v.render.toUTF8 = b := by
  unfold Value.readCanonical
  cases Value.read maxDepth b with
  | error e => simp [bind, Except.bind]
  | ok w =>
    simp only [bind, Except.bind]
    split
    · next h =>
      simp only [pure, Except.pure, Except.ok.injEq]
      exact ⟨fun e => ⟨e, e ▸ h⟩, fun ⟨e, _⟩ => e⟩
    · next h =>
      simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq, false_iff, not_and, Except.ok.injEq]
      rintro rfl
      exact h

theorem read_streams (maxDepth : Nat) (b : ByteArray) :
    Value.read maxDepth b =
      b.foldlM (Value.reader maxDepth).step (Value.reader maxDepth).start >>= (Value.reader maxDepth).finish := by
  rw [Value.read, Value.readIn_eq]
  rfl

private theorem not_begins_close (d : Nat) : ¬ Begins d ⟨#[93]⟩ := by
  rw [show Begins d ⟨#[93]⟩ ↔ Spelling.any.Begins d ⟨#[93]⟩ from Iff.rfl, begins_iff]
  rintro ⟨cs, u, s, hd, hs, -⟩
  have hdec : Utf8.decode [93] = some ([']'], .idle) := by decide
  rw [hdec, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, -⟩ := hd
  obtain ⟨rest, v, htext, -⟩ := (Scan.alive_run .any d [']']).mp (by rw [hs]; rfl)
  have hread := (Rfc8259.read?_iff_text (String.ofList (']' :: rest)) v).mpr
    (by simpa using Spelled.text_any.mp htext)
  revert hread
  simp [Rfc8259.read?, Rfc8259.read, Rfc8259.skipWs, Rfc8259.isWs, Rfc8259.value, Except.toOption, List.span,
    List.span.loop, Rfc8259.isNumberChar]

private theorem not_holds_close (v : Value) : ¬ Holds ⟨#[93]⟩ v := fun h =>
  not_begins_close v.depth ⟨.empty, v, by simpa using h, Nat.le_refl _⟩

private theorem holds_one : Holds ⟨#[49]⟩ (.integer 1) := by
  refine ⟨"1", by decide, ?_⟩
  refine Rfc8259.text_iff_strict.mpr ⟨[], ['1'], [], rfl, by simp [Rfc8259.Ws], .number ?_, by simp [Rfc8259.Ws]⟩
  refine ⟨false, ['1'], [], [], none, none, rfl, ⟨⟨by simp, by decide⟩, by simp⟩, .none, .none, ?_⟩
  simp [Rfc8259.numberOf, Rfc8259.digitsValue_eq, Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]

private theorem begins_one (d : Nat) : Begins d ⟨#[49]⟩ :=
  ⟨.empty, .integer 1, by simpa using holds_one, by simp [Value.depth]⟩

/-- The text `1` reads as the integer 1 under any bound, an example for the kills of what reads it. -/
theorem read_one (d : Nat) : Value.read d ⟨#[49]⟩ = .ok (.integer 1) :=
  (read_text d _ _).mpr ⟨holds_one, by simp [Value.depth]⟩

theorem read_text_rejects_null : kill% read_text (Value.read := fun _ _ => .ok .null) := by
  intro h
  exact not_holds_close .null ((h 0 ⟨#[93]⟩ .null).mp rfl).1

theorem read_canonical_rejects_null : kill% read_canonical (Value.read := fun _ _ => .ok .null) := by
  intro h
  obtain ⟨v, hv, hb⟩ := (h 0 (write (.boolean true)).toUTF8).mpr ⟨.boolean true, rfl, Nat.le_refl _, rfl⟩
  cases hv
  rw [Value.render_eq_write] at hb
  exact absurd (String.toByteArray_inj.mp hb) (by simp [write])

theorem read_streams_rejects_failure : kill% read_streams (Value.read := fun _ _ => .error ⟨0, ""⟩) := by
  intro h
  have := (h 0 ⟨#[49]⟩).trans (read_streams 0 ⟨#[49]⟩).symm
  rw [read_one] at this
  cases this

theorem read_streams_rejects_constant :
    kill% read_streams (Value.reader := fun _ =>
      { State := Unit, start := (), step := fun r _ => .ok r, finish := fun _ => .ok .null }) := by
  intro h
  have := h 0 ⟨#[93]⟩
  rw [byteArray_foldlM] at this
  exact not_holds_close .null ((read_text 0 _ .null).mp this).1

theorem read_begins_rejects_constant :
    kill% read_begins (Value.reader := fun _ =>
      { State := Unit, start := (), step := fun r _ => .ok r, finish := fun _ => .ok .null }) := by
  intro h
  exact not_begins_close 0 ((h 0 ⟨#[93]⟩).mp ⟨(), by rw [byteArray_foldlM]; rfl⟩)

theorem read_refuses (maxDepth : Nat) (b : ByteArray) (e : ReadError) (h : Value.read maxDepth b = .error e) :
    e.offset ≤ b.size ∧ Begins maxDepth (b.extract 0 e.offset) ∧
      (e.offset < b.size → ¬ Begins maxDepth (b.extract 0 (e.offset + 1))) :=
  refuses_in .any maxDepth b e h

theorem read_refuses_rejects_start : kill% read_refuses (Value.read := fun _ _ => .error ⟨0, ""⟩) := by
  intro h
  have := (h 0 ⟨#[49]⟩ ⟨0, ""⟩ rfl).2.2 (by decide)
  have hb : (⟨#[49]⟩ : ByteArray).extract 0 (0 + 1) = ⟨#[49]⟩ := ByteArray.extract_zero_size
  exact this (by rw [hb]; exact begins_one 0)

theorem read_refuses_applies : witness% read_refuses := by
  refine ⟨0, ⟨#[93]⟩, ?_⟩
  cases h : Value.read 0 ⟨#[93]⟩ with
  | error e => exact ⟨e, rfl⟩
  | ok v => exact absurd ((read_text 0 _ v).mp h).1 (not_holds_close v)

end ExactJSON
