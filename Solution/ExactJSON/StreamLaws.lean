module

public import Solution.ExactJSON.Read
public import Solution.ExactJSON.Utf8Laws
public import Solution.ExactJSON.ScannerLaws
public import Solution.ExactJSON.Read
public import Solution.ExactJSON.Write
public import ExactJSON.SpecRender
public import ExactJSON.TextLaws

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
  obtain ⟨offset, utf8, scan⟩ := r
  unfold Reader.step at h
  dsimp only at h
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

private def Covers (d : Nat) (p : List UInt8) (r : Reader) : Prop :=
  ∃ cs u s, Utf8.decode p = some (cs, u) ∧ Scan.run (Scan.start d) cs = some s ∧ s.allows u = true ∧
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

private theorem covers_prefix {d : Nat} {q : List UInt8} {x : UInt8} {r' : Reader}
    (h : Covers d (q ++ [x]) r') : ∃ r, Covers d q r := by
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
        cases hs₀ : Scan.run (Scan.start d) cs₀ with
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

private theorem foldlM_snoc (d : Nat) (q : List UInt8) (x : UInt8) :
    (q ++ [x]).foldlM Reader.step (Reader.start d) = q.foldlM Reader.step (Reader.start d) >>= (Reader.step · x) := by
  rw [List.foldlM_append]
  cases q.foldlM Reader.step (Reader.start d) with
  | error e => rfl
  | ok r => simp [List.foldlM_cons, List.foldlM_nil]

private theorem covers_snoc {d : Nat} {q : List UInt8} {x : UInt8} {r₀ r : Reader}
    (h₀ : Covers d q r₀) : Reader.step r₀ x = .ok r ↔ Covers d (q ++ [x]) r := by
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

private theorem fold_covers (d : Nat) (p : List UInt8) (r : Reader) :
    p.foldlM Reader.step (Reader.start d) = .ok r ↔ Covers d p r := by
  suffices ∀ l : List UInt8, ∀ r, l.reverse.foldlM Reader.step (Reader.start d) = .ok r ↔ Covers d l.reverse r by
    simpa using this p.reverse r
  intro l
  induction l with
  | nil =>
    intro r
    simp only [List.reverse_nil, List.foldlM_nil]
    constructor
    · intro h
      cases h
      exact ⟨[], .idle, Scan.start d, rfl, rfl, rfl, rfl⟩
    · rintro ⟨cs, u, s, h, hs, -, rfl⟩
      simp only [Utf8.decode_nil, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Scan.run, List.foldlM_nil] at hs
      cases hs
      rfl
  | cons x l ih =>
    intro r
    rw [List.reverse_cons, foldlM_snoc]
    cases hq : l.reverse.foldlM Reader.step (Reader.start d) with
    | error e =>
      simp only [bind, Except.bind, reduceCtorEq, false_iff]
      intro hc
      obtain ⟨r₀, h₀⟩ := covers_prefix hc
      rw [← ih r₀, hq] at h₀
      cases h₀
    | ok r₀ =>
      exact covers_snoc ((ih r₀).mp hq)

private theorem string_eq_ofList (s : String) : s = String.ofList s.toList := by simp

private theorem holds_iff (b : ByteArray) (v : Value) :
    Holds b v ↔ ∃ cs, String.fromUTF8? b = some (String.ofList cs) ∧ Rfc8259.Strict cs v := by
  simp only [Holds, Rfc8259.text_iff_strict]
  constructor
  · rintro ⟨s, hs, ht⟩
    exact ⟨s.toList, by rw [← string_eq_ofList]; exact hs, ht⟩
  · rintro ⟨cs, hs, ht⟩
    exact ⟨_, hs, by simpa using ht⟩

/-- Bytes that decode to the characters `cs`, then to the decoder's state `u`, begin a UTF-8 text whose characters
`P` holds of exactly when some characters after `cs` make one, the first of which the bytes of `u` begin. -/
private theorem beginsAs_iff {P : List Char → Prop} {p : ByteArray} {cs : List Char} {u : Utf8.State}
    (h : Utf8.decode p.data.toList = some (cs, u)) :
    BeginsAs P p ↔
      ∃ more, P (cs ++ more) ∧ ((more = [] ∧ u = .idle) ∨ ∃ c more', more = c :: more' ∧ u.Allows c) := by
  constructor
  · rintro ⟨rest, s, hs, hp⟩
    have e₂ := Utf8.fromUTF8?_eq_some_iff.mp hs
    rw [ByteArray.data_append, Array.toList_append, Utf8.decode_eq h, List.append_assoc] at e₂
    obtain ⟨more, hmore, -⟩ := Utf8.encode_append_inj e₂
    refine ⟨more, hmore ▸ hp, (Utf8.decode_extend_fromUTF8 h more).mp ⟨rest, ?_⟩⟩
    rw [← hmore, String.ofList_toList]
    exact hs
  · rintro ⟨more, hp, hm⟩
    obtain ⟨rest, hrest⟩ := (Utf8.decode_extend_fromUTF8 h more).mpr hm
    exact ⟨rest, _, hrest, by rwa [String.toList_ofList]⟩

/-- Bytes that decode to the characters `cs`, outside a character, begin a UTF-8 text whose characters `P` holds of
exactly when some characters after `cs` make one. -/
theorem beginsAs_idle {P : List Char → Prop} {p : ByteArray} {cs : List Char}
    (h : Utf8.decode p.data.toList = some (cs, .idle)) : BeginsAs P p ↔ ∃ more, P (cs ++ more) := by
  rw [beginsAs_iff h]
  constructor
  · rintro ⟨more, hp, -⟩
    exact ⟨more, hp⟩
  · rintro ⟨more, hp⟩
    refine ⟨more, hp, ?_⟩
    cases more with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons c more' => exact .inr ⟨c, more', rfl, List.nil_prefix⟩

/-- Bytes that decode to the characters `cs`, then to the first bytes of a character, begin a UTF-8 text whose
characters `P` holds of exactly when a character whose bytes those begin, and some characters after it, make one after
`cs`. -/
theorem beginsAs_pending {P : List Char → Prop} {p : ByteArray} {cs : List Char} {u : Utf8.State}
    (h : Utf8.decode p.data.toList = some (cs, u)) (hu : u ≠ .idle) :
    BeginsAs P p ↔ ∃ c, u.Allows c ∧ ∃ more, P (cs ++ c :: more) := by
  rw [beginsAs_iff h]
  constructor
  · rintro ⟨more, hp, ⟨-, h'⟩ | ⟨c, more', rfl, hc⟩⟩
    · exact absurd h' hu
    · exact ⟨c, hc, more', hp⟩
  · rintro ⟨c, hc, more, hp⟩
    exact ⟨c :: more, hp, .inr ⟨c, more, rfl, hc⟩⟩

private theorem begins_iff (d : Nat) (p : ByteArray) :
    Begins d p ↔
      ∃ cs u s, Utf8.decode p.data.toList = some (cs, u) ∧ Scan.run (Scan.start d) cs = some s ∧
        s.allows u = true := by
  have hb : Begins d p ↔ BeginsAs (fun cs => ∃ v, Rfc8259.Strict cs v ∧ v.depth ≤ d) p := by
    simp only [Begins, BeginsAs, Holds, Rfc8259.text_iff_strict]
    exact ⟨fun ⟨rest, v, ⟨s, hs, ht⟩, hd⟩ => ⟨rest, s, hs, v, ht, hd⟩,
      fun ⟨rest, s, hs, v, ht, hd⟩ => ⟨rest, v, ⟨s, hs, ht⟩, hd⟩⟩
  rw [hb]
  constructor
  · intro h
    obtain ⟨rest, s, hs, -⟩ := id h
    obtain ⟨⟨cs, u⟩, hdec⟩ : ∃ t, Utf8.decode p.data.toList = some t :=
      Option.isSome_iff_exists.mp ((Utf8.decode_isSome_iff_fromUTF8 p).mpr ⟨rest, s, hs⟩)
    by_cases hu : u = .idle
    · subst hu
      obtain ⟨more, v, ht, hd⟩ := (beginsAs_idle hdec).mp h
      obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp ((Scan.alive_run d cs).mpr ⟨more, v, ht, hd⟩)
      exact ⟨cs, .idle, st, hdec, hst, rfl⟩
    · obtain ⟨c, hc, more, v, ht, hd⟩ := (beginsAs_pending hdec hu).mp h
      obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp ((Scan.alive_run d cs).mpr ⟨c :: more, v, ht, hd⟩)
      have halive := (Scan.alive_run d (cs ++ [c])).mpr ⟨more, v, by simpa using ht, hd⟩
      rw [run_append_char, hst, Option.bind_some] at halive
      exact ⟨cs, u, st, hdec, hst, (state_allows hdec hu st).mpr ⟨c, hc, halive⟩⟩
  · rintro ⟨cs, u, st, hdec, hst, hw⟩
    by_cases hu : u = .idle
    · subst hu
      exact (beginsAs_idle hdec).mpr ((Scan.alive_run d cs).mp (by rw [hst]; rfl))
    · obtain ⟨c, hc, hstep⟩ := (state_allows hdec hu st).mp hw
      obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.mp hstep
      have hrun : Scan.run (Scan.start d) (cs ++ [c]) = some st' := by
        rw [run_append_char, hst, Option.bind_some, hst']
      obtain ⟨more, v, ht, hd⟩ := (Scan.alive_run d (cs ++ [c])).mp (by rw [hrun]; rfl)
      exact (beginsAs_pending hdec hu).mpr ⟨c, hc, more, v, by simpa using ht, hd⟩

theorem read_begins (maxDepth : Nat) (p : ByteArray) :
    (∃ s, p.data.toList.foldlM (Value.reader maxDepth).step (Value.reader maxDepth).start = .ok s) ↔
      Begins maxDepth p := by
  rw [begins_iff]
  simp only [Value.reader, fold_covers, Covers]
  constructor
  · rintro ⟨r, cs, u, s, h₁, h₂, h₃, -⟩
    exact ⟨cs, u, s, h₁, h₂, h₃⟩
  · rintro ⟨cs, u, s, h₁, h₂, h₃⟩
    exact ⟨_, cs, u, s, h₁, h₂, h₃, rfl⟩

private theorem fold_error (d : Nat) (p : List UInt8) (e : ReadError)
    (h : p.foldlM Reader.step (Reader.start d) = .error e) :
    e.offset < p.length ∧ (∃ r, (p.take e.offset).foldlM Reader.step (Reader.start d) = .ok r) ∧
      ¬ ∃ r, (p.take (e.offset + 1)).foldlM Reader.step (Reader.start d) = .ok r := by
  suffices ∀ l : List UInt8, l.reverse.foldlM Reader.step (Reader.start d) = .error e →
      e.offset < l.reverse.length ∧ (∃ r, (l.reverse.take e.offset).foldlM Reader.step (Reader.start d) = .ok r) ∧
        ¬ ∃ r, (l.reverse.take (e.offset + 1)).foldlM Reader.step (Reader.start d) = .ok r by
    simpa using this p.reverse (by simpa using h)
  intro l
  induction l with
  | nil => intro h; cases h
  | cons x l ih =>
    intro h
    rw [List.reverse_cons, foldlM_snoc] at h
    cases hq : l.reverse.foldlM Reader.step (Reader.start d) with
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
      obtain ⟨cs, u, s, -, -, -, rfl⟩ := (fold_covers d _ r₀).mp hq
      simp only at he
      refine ⟨by simp only [List.reverse_cons, List.length_append, List.length_singleton]; omega, ?_, ?_⟩
      · rw [List.reverse_cons, he, List.take_left' rfl]
        exact ⟨_, hq⟩
      · rw [List.reverse_cons, he, List.take_of_length_le (by simp)]
        rintro ⟨r, hr⟩
        rw [foldlM_snoc, hq] at hr
        change Reader.step ⟨l.reverse.length, u, s⟩ x = _ at hr
        rw [h'] at hr
        cases hr

/-- Why the reader refuses a byte: for the decoder's reason, when the decoder refuses it; else for the scanner's, for
the characters past ASCII that the decoder may go on to make, when the byte begins or goes on with one; else for the
character that the byte ends. -/
private theorem Reader.step_refusal {n : Nat} {u : Utf8.State} {s : Scan.State} {x : UInt8} {e : ReadError}
    (h : Reader.step ⟨n, u, s⟩ x = .error e) :
    (Utf8.step u x = none ∧ e.message = u.refusal.message) ∨
      (∃ bytes lo hi r, Utf8.step u x = some (.pending bytes lo hi r, none) ∧ Scan.stepRange s lo hi = false ∧
        e.message = (Scan.refusalRange s).message) ∨
      ∃ c, Utf8.step u x = some (.idle, some c) ∧ Scan.step s c = none ∧ e.message = (Scan.refusal s c).message := by
  unfold Reader.step at h
  dsimp only at h
  split at h
  · next hu =>
    cases h
    exact .inl ⟨hu, rfl⟩
  · next u' hu =>
    split at h
    · cases h
    · next hw =>
      cases h
      cases u' with
      | idle => exact absurd rfl (utf8_step_pending hu)
      | pending bytes lo hi r => exact .inr (.inl ⟨bytes, lo, hi, r, hu, by simpa [Scan.State.allows] using hw, rfl⟩)
  · next u' c hu =>
    split at h
    · cases h
    · next hs =>
      cases h
      obtain rfl := utf8_step_char hu
      exact .inr (.inr ⟨c, hu, hs, rfl⟩)

/-- Where and why the steps refuse bytes: at a byte after the bytes before it, which decode to characters that the
scanner takes, and to the decoder's state; for the decoder's reason, when the decoder refuses the byte; else for the
scanner's, for the characters past ASCII that the decoder may go on to make, when the byte begins or goes on with one;
else for the character that the byte ends. -/
theorem fold_refusal (d : Nat) (p : List UInt8) (e : ReadError)
    (h : p.foldlM Reader.step (Reader.start d) = .error e) :
    e.offset < p.length ∧ ∃ x cs u s, p.take (e.offset + 1) = p.take e.offset ++ [x] ∧
      Utf8.decode (p.take e.offset) = some (cs, u) ∧ Scan.run (Scan.start d) cs = some s ∧
      ((Utf8.step u x = none ∧ e.message = u.refusal.message) ∨
        (∃ bytes lo hi r, Utf8.step u x = some (.pending bytes lo hi r, none) ∧ Scan.stepRange s lo hi = false ∧
          e.message = (Scan.refusalRange s).message) ∨
        ∃ c, Utf8.step u x = some (.idle, some c) ∧ Scan.step s c = none ∧
          e.message = (Scan.refusal s c).message) := by
  obtain ⟨hlt, ⟨r, hr⟩, hno⟩ := fold_error d p e h
  obtain ⟨cs, u, s, hd, hs, -, rfl⟩ := (fold_covers d _ r).mp hr
  have htake : p.take (e.offset + 1) = p.take e.offset ++ [p[e.offset]] := List.take_succ_eq_append_getElem hlt
  refine ⟨hlt, p[e.offset], cs, u, s, htake, hd, hs, ?_⟩
  have hfold : p.foldlM Reader.step (Reader.start d) =
      Reader.step ⟨(p.take e.offset).length, u, s⟩ p[e.offset] >>= (p.drop (e.offset + 1)).foldlM Reader.step := by
    conv => lhs; rw [← List.take_append_drop (e.offset + 1) p]
    rw [List.foldlM_append, htake, foldlM_snoc, hr]
    rfl
  cases hstep : Reader.step ⟨(p.take e.offset).length, u, s⟩ p[e.offset] with
  | ok r' => exact absurd ⟨r', by rw [htake, foldlM_snoc, hr]; exact hstep⟩ hno
  | error e' =>
    rw [hfold, hstep] at h
    cases h
    exact Reader.step_refusal hstep

/-- Why the reader refuses at the end of the bytes, after its steps on all of them: as the text ending early when the
decoder ends them outside a character, else as ending inside one. -/
theorem finish_refusal (d : Nat) (p : List UInt8) (r : Reader) (e : ReadError)
    (hf : p.foldlM Reader.step (Reader.start d) = .ok r) (h : Reader.finish r = .error e) :
    e.offset = p.length ∧ ∃ cs u, Utf8.decode p = some (cs, u) ∧
      ((u = .idle ∧ e.message = Refusal.early.message) ∨ (u ≠ .idle ∧ e.message = Refusal.inside.message)) := by
  obtain ⟨cs, u, s, hd, -, -, rfl⟩ := (fold_covers d p r).mp hf
  unfold Reader.finish at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, cs, .idle, hd, .inl ⟨rfl, rfl⟩⟩
  · cases h
    exact ⟨rfl, cs, _, hd, .inr ⟨nofun, rfl⟩⟩

private theorem take_extract (b : ByteArray) (k : Nat) : (b.extract 0 k).data.toList = b.data.toList.take k := by
  simp [ByteArray.data_extract, List.extract_eq_take_drop]

private theorem finish_ok {n : Nat} {u : Utf8.State} {s : Scan.State} {v : Value} :
    Reader.finish ⟨n, u, s⟩ = .ok v ↔ u = .idle ∧ Scan.finish s = some v := by
  unfold Reader.finish
  dsimp only
  cases u with
  | pending => simp
  | idle =>
    cases Scan.finish s with
    | none => simp
    | some w => simp [eq_comm]

/-- The reader reads the bytes as its steps on them from its start, then its finish. -/
theorem Value.run_eq (d : Nat) (b : ByteArray) :
    (Value.reader d).run b = (b.data.toList.foldlM Reader.step (Reader.start d)).bind Reader.finish := by
  rw [ByteReader.run, (Value.reader d).feed_eq]
  rfl

private theorem read_ok (d : Nat) (b : ByteArray) (v : Value) :
    (Value.reader d).run b = .ok v ↔
      ∃ cs, Utf8.decode b.data.toList = some (cs, .idle) ∧
        ((Scan.run (Scan.start d) cs).bind Scan.finish) = some v := by
  rw [Value.run_eq]
  cases hf : b.data.toList.foldlM Reader.step (Reader.start d) with
  | error e =>
    simp only [Except.bind, reduceCtorEq, false_iff, not_exists, not_and]
    intro cs hd hfin
    cases hs : Scan.run (Scan.start d) cs with
    | none => rw [hs] at hfin; cases hfin
    | some s =>
      have := (fold_covers d _ _).mpr ⟨cs, .idle, s, hd, hs, rfl, rfl⟩
      rw [hf] at this
      cases this
  | ok r =>
    obtain ⟨cs, u, s, hd, hs, -, rfl⟩ := (fold_covers _ _ r).mp hf
    change Reader.finish ⟨b.data.toList.length, u, s⟩ = _ ↔ _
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

/-- The decoder ends bytes outside a character, with the characters `cs`, exactly when the bytes are the UTF-8 text
of `cs`. -/
theorem decode_idle_iff (b : ByteArray) (cs : List Char) :
    Utf8.decode b.data.toList = some (cs, .idle) ↔ String.fromUTF8? b = some (String.ofList cs) := by
  constructor
  · intro h
    rw [Utf8.fromUTF8?_eq_some_iff, String.toList_ofList, Utf8.decode_eq h]
    simp [Utf8.State.bytes]
  · intro h
    rw [Utf8.fromUTF8?_eq_some_iff, String.toList_ofList] at h
    rw [h, Utf8.decode_encode]

theorem read_text (maxDepth : Nat) (b : ByteArray) (v : Value) :
    (Value.reader maxDepth).run b = .ok v ↔ Holds b v ∧ v.depth ≤ maxDepth := by
  rw [read_ok, holds_iff]
  simp only [Scan.finish_run, decode_idle_iff]
  constructor
  · rintro ⟨cs, hd, hs, hdepth⟩
    exact ⟨⟨cs, hd, hs⟩, hdepth⟩
  · rintro ⟨⟨cs, hd, hs⟩, hdepth⟩
    exact ⟨cs, hd, hs, hdepth⟩

theorem holds_render (v : Value) : Holds v.render.toUTF8 v :=
  Value.render_eq_write v ▸ holds_write v

/-- The reader reads back what the writer writes: the text of a value within the bound reads as it. -/
theorem read_render {d : Nat} {v : Value} (hd : v.depth ≤ d) : (Value.reader d).run v.render.toUTF8 = .ok v :=
  (read_text d _ v).mpr ⟨holds_render v, hd⟩

theorem read_canonical (maxDepth : Nat) (b : ByteArray) :
    (∃ v, (Value.reader maxDepth).run b = .ok v ∧ (Value.render v).toUTF8 = b) ↔
      ∃ v, v.depth ≤ maxDepth ∧ b = (write v).toUTF8 := by
  constructor
  · rintro ⟨v, hr, rfl⟩
    exact ⟨v, ((read_text maxDepth _ v).mp hr).2, by rw [Value.render_eq_write]⟩
  · rintro ⟨v, hd, rfl⟩
    rw [← Value.render_eq_write]
    exact ⟨v, read_render hd, rfl⟩

private theorem not_begins_close (d : Nat) : ¬ Begins d ⟨#[93]⟩ := by
  rw [begins_iff]
  rintro ⟨cs, u, s, hd, hs, -⟩
  have hdec : Utf8.decode [93] = some ([']'], .idle) := by decide
  rw [hdec, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, -⟩ := hd
  obtain ⟨rest, v, htext, -⟩ := (Scan.alive_run d [']']).mp (by rw [hs]; rfl)
  have hread := (Rfc8259.read?_iff_text (String.ofList (']' :: rest)) v).mpr
    (by simpa using Rfc8259.text_iff_strict.mpr htext)
  revert hread
  simp [Rfc8259.read?, Rfc8259.read, Rfc8259.skipWs, Rfc8259.isWs, Rfc8259.value, Except.toOption, List.span,
    List.span.loop, Rfc8259.isNumberChar]

private theorem not_holds_close (v : Value) : ¬ Holds ⟨#[93]⟩ v := fun h =>
  not_begins_close v.depth ⟨.empty, v, by simpa using h, Nat.le_refl _⟩

/-- A reader that takes every byte and reads any bytes as null. -/
private def constant : ByteReader.{0} ReadError Value :=
  { State := Unit, start := (), step := fun r _ => .ok r, finish := fun _ => .ok .null }

private theorem constant_feed : ∀ (l : List UInt8), l.foldlM constant.step () = .ok ()
  | [] => rfl
  | _ :: l => constant_feed l

private theorem constant_run (b : ByteArray) : constant.run b = .ok .null := by
  rw [ByteReader.run, constant.feed_eq]
  show (b.data.toList.foldlM constant.step ()).bind constant.finish = _
  rw [constant_feed]
  rfl

theorem read_refuses (maxDepth : Nat) (b : ByteArray) (e : ReadError) (h : (Value.reader maxDepth).run b = .error e) :
    e.offset ≤ b.size ∧ Begins maxDepth (b.extract 0 e.offset) ∧
      (e.offset < b.size → ¬ Begins maxDepth (b.extract 0 (e.offset + 1))) := by
  have hsize : b.size = b.data.toList.length := (Array.length_toList (xs := b.data)).symm
  rw [Value.run_eq] at h
  cases hf : b.data.toList.foldlM Reader.step (Reader.start maxDepth) with
  | error e' =>
    rw [hf] at h
    cases h
    obtain ⟨hlt, hok, hno⟩ := fold_error _ _ _ hf
    refine ⟨by omega, ?_, fun _ => ?_⟩
    · rw [← read_begins, take_extract]
      exact hok
    · rw [← read_begins, take_extract]
      exact hno
  | ok r =>
    rw [hf] at h
    obtain ⟨cs, u, s, -, -, -, rfl⟩ := (fold_covers _ _ r).mp hf
    have he : e.offset = b.size := by
      have h' : Reader.finish ⟨b.data.toList.length, u, s⟩ = .error e := h
      unfold Reader.finish at h'
      simp only at h'
      split at h'
      · cases h'
      · cases h'
        exact hsize.symm
      · cases h'
        exact hsize.symm
    refine ⟨by omega, ?_, fun hlt => absurd hlt (by omega)⟩
    rw [he, ByteArray.extract_zero_size, ← read_begins]
    exact ⟨_, hf⟩

end ExactJSON
