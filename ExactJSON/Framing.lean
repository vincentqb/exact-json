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

end ExactJSON

end

public section

namespace ExactJSON

universe u v w

variable {σ : Type u} {ε : Type v} {β : Type w}

private def segEnd (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then (if b[i] = 10 then i else segEnd b (i + 1)) else i
termination_by b.size - i

private def failAt (step : σ → UInt8 → Except ε σ) (b : ByteArray) (i : Nat) (s : σ) : Nat :=
  if h : i < b.size then
    match step s b[i] with
    | .ok s' => failAt step b (i + 1) s'
    | .error _ => i
  else i
termination_by b.size - i

@[inline] private def scanSeg (step : σ → UInt8 → Except ε σ) (feed : σ → ByteArray → Except ε σ) (s : σ)
    (seg : ByteArray) : σ × Option UInt8 :=
  match feed s seg with
  | .ok s' => (s', none)
  | .error _ =>
    let k := failAt step seg 0 s
    if h : k < seg.size then
      match feed s (seg.extract 0 k) with
      | .ok c => (c, some seg[k])
      | .error _ => Lines.scan step s seg.data.toList
    else Lines.scan step s seg.data.toList

@[inline] private def segFeed (step : σ → UInt8 → Except ε σ) (feed : σ → ByteArray → Except ε σ)
    (b : ByteArray) (i j : Nat) (l : Lines σ) : Lines σ :=
  if i < j then
    match l with
    | .reading s₀ s _ =>
      match scanSeg step feed s (b.extract i j) with
      | (s', none) => .reading s₀ s' true
      | (c, some y) => .failed s₀ c y
    | .failed s₀ c y => .failed s₀ c y
  else l

@[specialize] private def feedLoop (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β)
    (feed : σ → ByteArray → Except ε σ) (b : ByteArray) (i : Nat) (l : Lines σ) (acc : Array (Except ε β)) :
    Lines σ × Array (Except ε β) :=
  if i < b.size then
    let j := segEnd b i
    let l' := segFeed step feed b i j l
    if hj : i ≤ j ∧ j < b.size then
      let r := Lines.step step finish l' 10
      feedLoop step finish feed b (j + 1) r.1 (r.2.elim acc acc.push)
    else (l', acc)
  else (l, acc)
termination_by b.size - i

def Lines.feed (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (feed : σ → ByteArray → Except ε σ)
    (l : Lines σ) (b : ByteArray) : Lines σ × Array (Except ε β) :=
  feedLoop step finish feed b 0 l #[]

private theorem drop_cons {b : ByteArray} {i : Nat} (h : i < b.size) :
    b.data.toList.drop i = b[i] :: b.data.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  rfl

private theorem le_failAt (step : σ → UInt8 → Except ε σ) (b : ByteArray) (i : Nat) (s : σ) :
    i ≤ failAt step b i s := by
  fun_induction failAt step b i s with
  | case1 i s h s' hs ih => omega
  | case2 i s h e hs => exact Nat.le_refl i
  | case3 i s h => exact Nat.le_refl i

private theorem failAt_stuck (step : σ → UInt8 → Except ε σ) (b : ByteArray) (i : Nat) (s c : σ) (y : UInt8)
    (hscan : Lines.scan step s (b.data.toList.drop i) = (c, some y)) :
    ∃ h : failAt step b i s < b.size,
      ((b.data.toList.drop i).take (failAt step b i s - i)).foldlM step s = .ok c ∧ b[failAt step b i s] = y := by
  have hsize : b.size = b.data.toList.length := (Array.length_toList (xs := b.data)).symm
  fun_induction failAt step b i s with
  | case1 i s h s' hs ih =>
    rw [drop_cons h] at hscan
    simp only [Lines.scan, hs] at hscan
    obtain ⟨hk, hfold, hy⟩ := ih hscan
    have hle := le_failAt step b (i + 1) s'
    refine ⟨hk, ?_, hy⟩
    rw [drop_cons h, show failAt step b (i + 1) s' - i = (failAt step b (i + 1) s' - (i + 1)) + 1 by omega,
      List.take_succ_cons, List.foldlM_cons, hs]
    exact hfold
  | case2 i s h e hs =>
    rw [drop_cons h] at hscan
    simp only [Lines.scan, hs] at hscan
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hscan |>.imp id (Option.some.inj ·)
    exact ⟨h, by simp; rfl, rfl⟩
  | case3 i s h =>
    rw [List.drop_eq_nil_of_le (by omega)] at hscan
    cases hscan

private theorem scan_fold (step : σ → UInt8 → Except ε σ) :
    ∀ {xs : List UInt8} {s : σ}, (Lines.scan step s xs).2 = none → xs.foldlM step s = .ok (Lines.scan step s xs).1
  | [], s, _ => rfl
  | x :: xs, s, h => by
    simp only [Lines.scan] at h ⊢
    cases hs : step s x with
    | error e => rw [hs] at h; cases h
    | ok s1 =>
      rw [hs] at h
      rw [List.foldlM_cons, hs]
      exact scan_fold step h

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

private theorem scan_of_ok (step : σ → UInt8 → Except ε σ) :
    ∀ {xs : List UInt8} {s s' : σ}, xs.foldlM step s = .ok s' → Lines.scan step s xs = (s', none)
  | [], s, s', h => by cases h; rfl
  | x :: xs, s, s', h => by
    rw [List.foldlM_cons] at h
    cases hs : step s x with
    | error e => rw [hs] at h; cases h
    | ok s1 =>
      rw [hs] at h
      simp only [Lines.scan, hs]
      exact scan_of_ok step h

private theorem scanSeg_eq (step : σ → UInt8 → Except ε σ) (feed : σ → ByteArray → Except ε σ)
    (hfeed : ∀ s b, feed s b = b.foldlM step s) (s : σ) (seg : ByteArray) :
    scanSeg step feed s seg = Lines.scan step s seg.data.toList := by
  unfold scanSeg
  rw [hfeed]
  cases h : seg.foldlM step s with
  | ok s' =>
    rw [byteArray_foldlM] at h
    exact (scan_of_ok step h).symm
  | error e =>
    rw [byteArray_foldlM] at h
    obtain ⟨c, y, hscan⟩ : ∃ c y, Lines.scan step s seg.data.toList = (c, some y) := by
      cases hsc : Lines.scan step s seg.data.toList with
      | mk c o =>
        cases o with
        | some y => exact ⟨c, y, rfl⟩
        | none =>
          have := scan_fold step (xs := seg.data.toList) (s := s) (by rw [hsc])
          rw [h] at this
          cases this
    have hscan0 : Lines.scan step s (seg.data.toList.drop 0) = (c, some y) := by rw [List.drop_zero]; exact hscan
    obtain ⟨hk, hfold, hy⟩ := failAt_stuck step seg 0 s c y hscan0
    show (let k := failAt step seg 0 s
      if h : k < seg.size then
        match feed s (seg.extract 0 k) with
        | .ok c => (c, some seg[k])
        | .error _ => Lines.scan step s seg.data.toList
      else Lines.scan step s seg.data.toList) = _
    simp only [dite_eq_left hk]
    rw [hfeed, byteArray_foldlM, extract_toList, List.drop_zero] at *
    rw [Nat.sub_zero] at hfold ⊢
    rw [hfold, hy, hscan]

private theorem segFeed_eq (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β)
    (feed : σ → ByteArray → Except ε σ) (hfeed : ∀ s b, feed s b = b.foldlM step s) (b : ByteArray) (i j : Nat) (l : Lines σ) (hseg : 10 ∉ (b.data.toList.drop i).take (j - i)) (hj : j ≤ b.size) :
    segFeed step feed b i j l = ((b.data.toList.drop i).take (j - i)).foldl (fun l x => (Lines.step step finish l x).1) l := by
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
      rw [scanSeg_eq step feed hfeed, extract_toList]
      exact (fold_scan step finish s₀ _ s p hne hseg).symm
    | failed s₀ c y => exact (fold_failed step finish s₀ c y _ hseg).symm
  · next hij =>
    rw [show j - i = 0 by omega, List.take_zero]
    rfl

private theorem feedLoop_eq (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β)
    (feed : σ → ByteArray → Except ε σ) (hfeed : ∀ s b, feed s b = b.foldlM step s) (b : ByteArray) (i : Nat) (l : Lines σ) (acc : Array (Except ε β)) :
    feedLoop step finish feed b i l acc = (b.data.toList.drop i).foldl (fstep step finish) (l, acc) := by
  have hsize : b.size = b.data.toList.length := (Array.length_toList (xs := b.data)).symm
  fun_induction feedLoop step finish feed b i l acc with
  | case1 i l acc h j l' hj r ih =>
    rw [ih]
    obtain ⟨h1, h2, h3, h4⟩ := segEnd_spec b i
    have hd : b.data.toList.drop i =
        (b.data.toList.drop i).take (segEnd b i - i) ++ b.data.toList.drop (segEnd b i) := by
      have := List.take_append_drop (segEnd b i - i) (b.data.toList.drop i)
      rw [List.drop_drop, show i + (segEnd b i - i) = segEnd b i by omega] at this
      exact this.symm
    rw [hd, List.foldl_append, h4 hj.2, List.foldl_cons, fold_quiet step finish _ l acc h3,
      ← segFeed_eq step finish feed hfeed b i (segEnd b i) l h3 (by omega)]
  | case2 i l acc h j l' hj =>
    obtain ⟨h1, h2, h3, h4⟩ := segEnd_spec b i
    have hje : segEnd b i = b.size := by omega
    have ht : (b.data.toList.drop i).take (segEnd b i - i) = b.data.toList.drop i := by
      apply List.take_of_length_le
      simp only [List.length_drop]
      omega
    have h3' : 10 ∉ b.data.toList.drop i := by rw [← ht]; exact h3
    rw [fold_quiet step finish _ l acc h3', ← ht, ← segFeed_eq step finish feed hfeed b i (segEnd b i) l h3 (by omega)]
  | case3 i l acc h =>
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

private theorem feed_list (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) :
    ∀ (xs : List UInt8) (l : Lines σ) (acc : Array (Except ε β)),
      xs.foldl (fstep step finish) (l, acc) =
        ((FramedReader.outputs (Lines.step step finish) l xs).1,
          acc ++ (FramedReader.outputs (Lines.step step finish) l xs).2.toArray)
  | [], l, acc => by simp [FramedReader.outputs]
  | x :: xs, l, acc => by
    rw [List.foldl_cons]
    simp only [fstep]
    rw [feed_list step finish xs]
    cases h : (Lines.step step finish l x).2 <;> simp [FramedReader.outputs, h]

theorem Lines.feed_eq (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (feed : σ → ByteArray → Except ε σ)
    (hfeed : ∀ s b, feed s b = b.foldlM step s) (l : Lines σ) (b : ByteArray) :
    Lines.feed step finish feed l b =
      let r := FramedReader.outputs (Lines.step step finish) l b.data.toList
      (r.1, r.2.toArray) := by
  unfold Lines.feed
  rw [feedLoop_eq step finish feed hfeed, List.drop_zero, feed_list]
  simp

end ExactJSON

end

@[expose] public section

namespace ExactJSON

universe u v w

variable {ε : Type v} {β : Type w}

@[inline] def ByteReader.lines (r : ByteReader.{u} ε β) : FramedReader.{u} ε β where
  State := Lines r.State
  start := Lines.start r.start
  step := Lines.step r.step r.finish
  feed := Lines.feed r.step r.finish r.feed
  finish := Lines.finish r.step r.finish
  feed_eq := Lines.feed_eq r.step r.finish r.feed r.feed_eq

def ByteReader.eachLine {ε : Type} (r : ByteReader.{u} ε β) (b : ByteArray) : Except (LinesError ε) (Array β) :=
  let fed := r.lines.feed r.lines.start b
  match fed.2.zipIdx.mapM fun (o, i) => o.mapError (LinesError.line i) with
  | .error e => .error e
  | .ok vs => if (r.lines.finish fed.1).isNone then .ok vs else .error .unended

def Value.readLines (sp : Spelling) (maxDepth : Nat) (b : ByteArray) : Except (LinesError ReadError) (Array Value) :=
  (Value.reader sp maxDepth).eachLine b

end ExactJSON

end
