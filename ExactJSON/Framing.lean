module

public import ExactJSON.Read

@[expose] public section

namespace ExactJSON

universe u v w

variable {σ : Type u} {ε : Type v} {β : Type w}

inductive LinesState (σ : Type u) where
  | reading (start current : σ) (pending : Bool)
  | failed (start before : σ) (byte : UInt8)

abbrev Lines (σ : Type u) : Type u := LinesState σ

def Lines.start (s : σ) : Lines σ := .reading s s false

@[inline] def Lines.step (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) :
    Lines σ → UInt8 → Lines σ × Option (Except ε β)
  | .reading s₀ s _, x =>
    if x = 10 then (.reading s₀ s₀ false, some (finish s))
    else
      match step s x with
      | .ok s' => (.reading s₀ s' true, none)
      | .error _ => (.failed s₀ s x, none)
  | .failed s₀ b y, x =>
    if x = 10 then (.reading s₀ s₀ false, some ((step b y).bind finish)) else (.failed s₀ b y, none)

def Lines.finish (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) :
    Lines σ → Option (Except ε β)
  | .reading _ s p => if p then some (finish s) else none
  | .failed _ b y => some ((step b y).bind finish)

@[inline] def ByteReader.lines (r : ByteReader.{u} ε β) : LineReader.{u} ε β :=
  ⟨Lines r.State, Lines.start r.start, Lines.step r.step r.finish, Lines.finish r.step r.finish⟩

class Lines.Bulk (step : σ → UInt8 → Except ε σ) where
  scan : σ → ByteArray → σ × Option UInt8
  scan_eq : ∀ s b, scan s b = Lines.scan step s b.data.toList

instance (priority := low) Lines.Bulk.byFold (step : σ → UInt8 → Except ε σ) : Lines.Bulk step :=
  ⟨fun s b => Lines.scan step s b.data.toList, fun _ _ => rfl⟩

def Lines.feed (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) [Lines.Bulk step] (l : Lines σ)
    (b : ByteArray) : Lines σ × Array (Except ε β) :=
  b.foldl (fun acc x =>
    let r := Lines.step step finish acc.1 x
    (r.1, r.2.elim acc.2 acc.2.push)) (l, #[])

def Value.readStream (sp : Spelling) (maxDepth : Nat) : Lines Reader := (Value.reader sp maxDepth).lines.start

def Reader.stepText (r : Reader) (x : UInt8) : Except String Reader := (Reader.step r x).mapError ReadError.text

def Reader.decode {α : Type u} [FromValue α] (r : Reader) : Except String α :=
  ((Reader.finish r).mapError ReadError.text).bind fromValue?

end ExactJSON

end

public section

namespace ExactJSON

universe u v w

variable {σ : Type u} {ε : Type v} {β : Type w}

private theorem scan_mapError {ε' : Type w} (step : σ → UInt8 → Except ε σ) (g : ε → ε') :
    ∀ (l : List UInt8) (s : σ), Lines.scan (fun r x => (step r x).mapError g) s l = Lines.scan step s l
  | [], s => rfl
  | x :: l, s => by
    simp only [Lines.scan]
    cases h : step s x with
    | error e => rfl
    | ok s' => exact scan_mapError step g l s'

instance : Lines.Bulk Reader.step := ⟨Reader.scan, fun _ _ => rfl⟩

instance : Lines.Bulk Reader.stepText where
  scan := Reader.scan
  scan_eq r b := by
    show Lines.scan Reader.step r b.data.toList =
      Lines.scan (fun r x => (Reader.step r x).mapError ReadError.text) r b.data.toList
    rw [scan_mapError]

private def segEnd (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then (if b[i] = 10 then i else segEnd b (i + 1)) else i
termination_by b.size - i

@[inline] private def segFeed (step : σ → UInt8 → Except ε σ) [Lines.Bulk step]
    (b : ByteArray) (i j : Nat) (l : Lines σ) : Lines σ :=
  if i < j then
    match l with
    | .reading s₀ s _ =>
      match Lines.Bulk.scan (step := step) s (b.extract i j) with
      | (s', none) => .reading s₀ s' true
      | (c, some y) => .failed s₀ c y
    | .failed s₀ c y => .failed s₀ c y
  else l

@[specialize] private def feedLoop (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) [Lines.Bulk step]
    (b : ByteArray) (i : Nat) (l : Lines σ) (acc : Array (Except ε β)) : Lines σ × Array (Except ε β) :=
  if i < b.size then
    let j := segEnd b i
    let l' := segFeed step b i j l
    if hj : i ≤ j ∧ j < b.size then
      let r := Lines.step step finish l' 10
      feedLoop step finish b (j + 1) r.1 (r.2.elim acc acc.push)
    else (l', acc)
  else (l, acc)
termination_by b.size - i

def Lines.feedFast (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) [Lines.Bulk step] (l : Lines σ)
    (b : ByteArray) : Lines σ × Array (Except ε β) :=
  feedLoop step finish b 0 l #[]

private theorem byteArray_foldl {γ : Type v} (f : γ → UInt8 → γ) (init : γ) (b : ByteArray) :
    b.foldl f init = b.data.toList.foldl f init := by
  unfold ByteArray.foldl
  rw [byteArray_foldlM (m := Id), List.foldlM_pure]
  rfl

private theorem drop_cons {b : ByteArray} {i : Nat} (h : i < b.size) :
    b.data.toList.drop i = b[i] :: b.data.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  rfl

private theorem segEnd_spec (b : ByteArray) (i : Nat) :
    i ≤ segEnd b i ∧ segEnd b i ≤ max i b.size ∧ 10 ∉ (b.data.toList.drop i).take (segEnd b i - i) ∧
      (segEnd b i < b.size → b.data.toList.drop (segEnd b i) = 10 :: b.data.toList.drop (segEnd b i + 1)) := by
  fun_induction segEnd b i with
  | case1 i h hb =>
    refine ⟨Nat.le_refl i, by omega, by simp, fun _ => ?_⟩
    rw [drop_cons h, hb]
  | case2 i h hb ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨by omega, by omega, ?_, h4⟩
    rw [drop_cons h, show segEnd b (i + 1) - i = (segEnd b (i + 1) - (i + 1)) + 1 by omega, List.take_succ_cons]
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact hb he.symm
    · exact h3 hm
  | case3 i h => exact ⟨Nat.le_refl i, by omega, by simp, fun h' => absurd h' h⟩

private theorem extract_toList (b : ByteArray) (i j : Nat) :
    (b.extract i j).data.toList = (b.data.toList.drop i).take (j - i) := by
  simp [ByteArray.extract, ByteArray.copySlice, Array.toList_extract, List.extract]

private abbrev fstep (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) :
    Lines σ × Array (Except ε β) → UInt8 → Lines σ × Array (Except ε β) := fun acc x =>
  let r := Lines.step step finish acc.1 x
  (r.1, r.2.elim acc.2 acc.2.push)

private theorem fold_quiet (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) :
    ∀ (xs : List UInt8) (l : Lines σ) (acc : Array (Except ε β)), 10 ∉ xs →
      xs.foldl (fstep step finish) (l, acc) = (xs.foldl (fun l x => (Lines.step step finish l x).1) l, acc)
  | [], l, acc, _ => rfl
  | x :: xs, l, acc, hx => by
    have hx0 : x ≠ 10 := fun h => hx (h ▸ List.mem_cons_self ..)
    have hxs : 10 ∉ xs := fun h => hx (List.mem_cons_of_mem _ h)
    have hn : (Lines.step step finish l x).2 = none := by
      cases l with
      | reading s₀ s p =>
        simp only [Lines.step, hx0, ite_false]
        cases step s x <;> rfl
      | failed s₀ c y => simp [Lines.step, hx0]
    rw [List.foldl_cons, List.foldl_cons]
    show xs.foldl (fstep step finish) ((Lines.step step finish l x).1,
      (Lines.step step finish l x).2.elim acc acc.push) = _
    rw [hn]
    exact fold_quiet step finish xs _ acc hxs

private theorem fold_failed (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ c : σ) (y : UInt8) :
    ∀ xs : List UInt8, 10 ∉ xs →
      xs.foldl (fun l x => (Lines.step step finish l x).1) (.failed s₀ c y) = .failed s₀ c y
  | [], _ => rfl
  | x :: xs, hx => by
    have hx0 : x ≠ 10 := fun h => hx (h ▸ List.mem_cons_self ..)
    rw [List.foldl_cons]
    simp only [Lines.step, hx0, ite_false]
    exact fold_failed step finish s₀ c y xs (fun h => hx (List.mem_cons_of_mem _ h))

private theorem fold_scan (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ) :
    ∀ (xs : List UInt8) (s : σ) (p : Bool), xs ≠ [] → 10 ∉ xs →
      xs.foldl (fun l x => (Lines.step step finish l x).1) (.reading s₀ s p) =
        match Lines.scan step s xs with
        | (s', none) => .reading s₀ s' true
        | (c, some y) => .failed s₀ c y
  | [], _, _, h, _ => absurd rfl h
  | x :: xs, s, p, _, hx => by
    have hx0 : x ≠ 10 := fun h => hx (h ▸ List.mem_cons_self ..)
    have hxs : 10 ∉ xs := fun h => hx (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons]
    simp only [Lines.scan]
    cases hs : step s x with
    | error e =>
      simp only [Lines.step, hx0, ite_false, hs]
      exact fold_failed step finish s₀ s x xs hxs
    | ok s1 =>
      simp only [Lines.step, hx0, ite_false, hs]
      cases xs with
      | nil => rfl
      | cons z zs => exact fold_scan step finish s₀ (z :: zs) s1 true (List.cons_ne_nil _ _) hxs

private theorem segFeed_eq (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) [Lines.Bulk step]
    (b : ByteArray) (i j : Nat) (l : Lines σ) (hseg : 10 ∉ (b.data.toList.drop i).take (j - i)) (hj : j ≤ b.size) :
    segFeed step b i j l = ((b.data.toList.drop i).take (j - i)).foldl (fun l x => (Lines.step step finish l x).1) l := by
  unfold segFeed
  split
  · next hij =>
    have hne : (b.data.toList.drop i).take (j - i) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_drop, Array.length_toList, List.length_nil] at this
      have hs : b.size = b.data.size := rfl
      omega
    cases l with
    | reading s₀ s p =>
      dsimp only
      rw [Lines.Bulk.scan_eq, extract_toList]
      exact (fold_scan step finish s₀ _ s p hne hseg).symm
    | failed s₀ c y => exact (fold_failed step finish s₀ c y _ hseg).symm
  · next hij =>
    rw [show j - i = 0 by omega, List.take_zero]
    rfl

private theorem feedLoop_eq (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) [Lines.Bulk step]
    (b : ByteArray) (i : Nat) (l : Lines σ) (acc : Array (Except ε β)) :
    feedLoop step finish b i l acc = (b.data.toList.drop i).foldl (fstep step finish) (l, acc) := by
  have hsize : b.size = b.data.toList.length := (Array.length_toList (xs := b.data)).symm
  fun_induction feedLoop step finish b i l acc with
  | case1 i l acc h j l' hj r ih =>
    rw [ih]
    obtain ⟨h1, h2, h3, h4⟩ := segEnd_spec b i
    have hd : b.data.toList.drop i =
        (b.data.toList.drop i).take (segEnd b i - i) ++ b.data.toList.drop (segEnd b i) := by
      have := List.take_append_drop (segEnd b i - i) (b.data.toList.drop i)
      rw [List.drop_drop, show i + (segEnd b i - i) = segEnd b i by omega] at this
      exact this.symm
    rw [hd, List.foldl_append, h4 hj.2, List.foldl_cons, fold_quiet step finish _ l acc h3,
      ← segFeed_eq step finish b i (segEnd b i) l h3 (by omega)]
  | case2 i l acc h j l' hj =>
    obtain ⟨h1, h2, h3, h4⟩ := segEnd_spec b i
    have hje : segEnd b i = b.size := by omega
    have ht : (b.data.toList.drop i).take (segEnd b i - i) = b.data.toList.drop i := by
      apply List.take_of_length_le
      simp only [List.length_drop]
      omega
    have h3' : 10 ∉ b.data.toList.drop i := by rw [← ht]; exact h3
    rw [fold_quiet step finish _ l acc h3', ← ht, ← segFeed_eq step finish b i (segEnd b i) l h3 (by omega)]
  | case3 i l acc h =>
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

@[csimp] theorem Lines.feed_eq_feedFast : @Lines.feed = @Lines.feedFast := by
  funext σ ε β step finish inst l b
  unfold Lines.feed Lines.feedFast
  rw [byteArray_foldl, feedLoop_eq, List.drop_zero]

end ExactJSON

end
