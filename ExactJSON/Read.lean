module

public import ExactJSON.Utf8
public import ExactJSON.Scanner

@[expose] public section

namespace ExactJSON

universe v w

@[inline] def Scan.State.allows (s : Scan.State) : Utf8.State → Bool
  | .idle => true
  | .pending _ lo hi _ => Scan.stepRange s lo hi

structure ReaderState where
  offset : Nat
  utf8 : Utf8.State
  scan : Scan.State

abbrev Reader : Type := ReaderState

def Reader.start (sp : Spelling) (maxDepth : Nat) : Reader := ⟨0, .idle, Scan.start sp maxDepth⟩

@[inline] def Reader.step (r : Reader) (x : UInt8) : Except ReadError Reader :=
  match Utf8.step r.utf8 x with
  | none => .error ⟨r.offset, "not UTF-8"⟩
  | some (u, none) =>
    if r.scan.allows u then .ok ⟨r.offset + 1, u, r.scan⟩
    else .error ⟨r.offset, "no text of this spelling goes on with this character"⟩
  | some (u, some c) =>
    match Scan.step r.scan c with
    | some s => .ok ⟨r.offset + 1, u, s⟩
    | none => .error ⟨r.offset, "no text of this spelling goes on with this character"⟩

def Reader.finish (r : Reader) : Except ReadError Value :=
  match r.utf8, Scan.finish r.scan with
  | .idle, some v => .ok v
  | _, _ => .error ⟨r.offset, "the text ends early"⟩

private theorem foldlM_loopM {β : Type v} {m : Type v → Type w} [Monad m] [LawfulMonad m]
    (f : β → UInt8 → m β) (as : ByteArray) (h : as.size ≤ as.size) :
    ∀ (i j : Nat) (acc : β), j + i = as.size →
      ByteArray.foldlM.loop f as as.size h i j acc = (as.data.toList.drop j).foldlM f acc := by
  have hsize : as.size = as.data.toList.length := (Array.length_toList (xs := as.data)).symm
  intro i
  induction i with
  | zero =>
    intro j acc hj
    unfold ByteArray.foldlM.loop
    rw [dite_eq_right (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ i ih =>
    intro j acc hj
    unfold ByteArray.foldlM.loop
    rw [dite_eq_left (by omega), List.drop_eq_getElem_cons (l := as.data.toList) (i := j) (by omega),
      List.foldlM_cons]
    simp only
    congr
    funext b
    exact ih (j + 1) b (by omega)

theorem byteArray_foldlM {β : Type v} {m : Type v → Type w} [Monad m] [LawfulMonad m] (f : β → UInt8 → m β)
    (init : β) (b : ByteArray) : b.foldlM f init = b.data.toList.foldlM f init := by
  unfold ByteArray.foldlM
  rw [dite_eq_left (Nat.le_refl _)]
  exact foldlM_loopM f b _ b.size 0 init (by omega)

def Reader.feed (r : Reader) (b : ByteArray) : Except ReadError Reader := b.foldlM Reader.step r

end ExactJSON

end

public section

namespace ExactJSON

@[inline] private def gapByte (x : UInt8) : Bool :=
  x.toNat == 0x20 || x.toNat == 0x09 || x.toNat == 0x0A || x.toNat == 0x0D

@[inline] private def special (x : UInt8) : Bool := x ≤ 0x22 && (x.toNat == 0x22 || gapByte x)

private def gapRun (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then (if gapByte b[i] then gapRun b (i + 1) else i) else i
termination_by b.size - i

private theorem drop_cons {b : ByteArray} {i : Nat} (h : i < b.size) :
    b.data.toList.drop i = b[i] :: b.data.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  rfl

private theorem gapRun_spec (b : ByteArray) (i : Nat) :
    ∃ k, gapRun b i = i + k ∧ i + k ≤ max i b.size ∧ (∀ x ∈ (b.data.toList.drop i).take k, gapByte x = true) := by
  fun_induction gapRun b i with
  | case1 i h hp ih =>
    obtain ⟨k, h1, h2, h3⟩ := ih
    refine ⟨k + 1, by omega, by omega, ?_⟩
    rw [drop_cons h, List.take_succ_cons]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact h3 x hx
  | case2 i h hp => exact ⟨0, rfl, by omega, by simp⟩
  | case3 i h => exact ⟨0, rfl, by omega, by simp⟩

private theorem gapRun_gt {b : ByteArray} {i : Nat} (h : i < b.size) (hp : gapByte b[i] = true) :
    i < gapRun b i ∧ gapRun b i ≤ b.size := by
  have := gapRun_spec b (i + 1)
  rw [gapRun, dite_eq_left h, ite_eq_left hp]
  obtain ⟨k, h1, h2, -⟩ := this
  omega

@[noinline] private def takeHeld (st : Scan.State) : String × Scan.State :=
  match st.mode with
  | .string _ held _ _ => (held, { st with mode := .value })
  | _ => ("", st)

@[inline] private def allowsIn (sp : Spelling) (e : Scan.Escape) (o : Scan.Order) : Utf8.State → Bool
  | .idle => true
  | .pending _ lo hi _ =>
    match sp, e with
    | .any, .none => Scan.wide .any lo hi
    | .canonical, .none => Scan.wide .canonical (max lo (Scan.floor o)) hi
    | _, _ => false

@[inline] private def isClose : Scan.Escape → Char → Bool
  | .none, c => c == '"'
  | _, _ => false

private inductive StrEnd where
  | fail (i : Nat) (notUtf8 : Bool)
  | stop (i : Nat) (u : Utf8.State) (held : String) (e : Scan.Escape) (o : Scan.Order)

private def strLoop (b : ByteArray) (sp : Spelling) (i : Nat) (u : Utf8.State) (held : String) (e : Scan.Escape)
    (o : Scan.Order) : StrEnd :=
  if h : i < b.size then
    match Utf8.step u b[i] with
    | none => .fail i true
    | some (u', none) => if allowsIn sp e o u' then strLoop b sp (i + 1) u' held e o else .fail i false
    | some (u', some c) =>
      if isClose e c then .stop i u held e o
      else
        match Scan.strChar sp held e o c with
        | some (held', e', o') => strLoop b sp (i + 1) u' held' e' o'
        | none => .fail i false
  else .stop i u held e o
termination_by b.size - i

private def StrEnd.pos : StrEnd → Nat
  | .fail i _ => i
  | .stop i _ _ _ _ => i

private theorem strLoop_pos (b : ByteArray) (sp : Spelling) (i : Nat) (u : Utf8.State) (held : String)
    (e : Scan.Escape) (o : Scan.Order) :
    i ≤ (strLoop b sp i u held e o).pos ∧ (strLoop b sp i u held e o).pos ≤ max i b.size := by
  fun_induction strLoop b sp i u held e o <;> simp_all [StrEnd.pos] <;> omega

private def msgOf (bad : Bool) : String :=
  if bad then "not UTF-8" else "no text of this spelling goes on with this character"

private def Reader.runString (b : ByteArray) (i : Nat) (r : Reader) : Except ReadError (Nat × Reader) :=
  match r with
  | ⟨off, u, st⟩ =>
    match st.mode with
    | .string key _ e o =>
      match takeHeld st with
      | (held, st') =>
        match strLoop b st'.spelling i u held e o with
        | .fail j bad => .error ⟨off + (j - i), msgOf bad⟩
        | .stop j u' held' e' o' => .ok (j, ⟨off + (j - i), u', { st' with mode := .string key held' e' o' }⟩)
    | _ => .ok (i, ⟨off, u, st⟩)

private theorem runString_le {b : ByteArray} {i : Nat} {r : Reader} {j : Nat} {r' : Reader}
    (h : Reader.runString b i r = .ok (j, r')) : i ≤ j ∧ j ≤ max i b.size := by
  obtain ⟨off, u, st⟩ := r
  simp only [Reader.runString] at h
  split at h
  · next key held e o hm =>
    generalize takeHeld st = q at h
    obtain ⟨held₀, st'⟩ := q
    simp only at h
    have hp := strLoop_pos b st'.spelling i u held₀ e o
    generalize strLoop b st'.spelling i u held₀ e o = res at h hp
    cases res with
    | fail k bad => cases h
    | stop k u' held' e' o' =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simpa [StrEnd.pos] using hp
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    omega

@[inline] private def gapMode (st : Scan.State) : Bool :=
  match st.spelling, st.mode with
  | .any, .value | .any, .key | .any, .colon | .any, .after => true
  | _, _ => false

private def Reader.slowRun (b : ByteArray) (i : Nat) (r : Reader) : Except ReadError (Nat × Reader) :=
  if h : i < b.size then
    if special b[i] then .ok (i, r)
    else
      match Reader.step r b[i] with
      | .ok r' => Reader.slowRun b (i + 1) r'
      | .error e => .error e
  else .ok (i, r)
termination_by b.size - i

private theorem slowRun_le (b : ByteArray) (i : Nat) (r : Reader) :
    ∀ {j : Nat} {r' : Reader}, Reader.slowRun b i r = .ok (j, r') → i ≤ j ∧ j ≤ max i b.size ∧
      (i < b.size → special b[i]! = false → i + 1 ≤ j) := by
  fun_induction Reader.slowRun b i r with
  | case1 i r h hs =>
    intro j r' hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    refine ⟨by omega, by omega, fun _ hn => ?_⟩
    simp_all [getElem!_pos]
  | case2 i r h hs r₁ hstep ih =>
    intro j r' hr
    have := ih hr
    omega
  | case3 i r h hs e hstep => intro j r' hr; cases hr
  | case4 i r h => intro j r' hr; simp only [Except.ok.injEq, Prod.mk.injEq] at hr; omega

private def Reader.feedFrom (b : ByteArray) (i : Nat) (r : Reader) : Except ReadError Reader :=
  if h : i < b.size then
    if hq : b[i].toNat == 0x22 then
      match Reader.step r b[i] with
      | .ok r' =>
        match hs : Reader.runString b (i + 1) r' with
        | .ok (j, r'') =>
          have hj := runString_le hs
          Reader.feedFrom b j r''
        | .error e => .error e
      | .error e => .error e
    else if hg : gapByte b[i] then
      match r with
      | ⟨off, .idle, st⟩ =>
        if gapMode st then
          have hj := gapRun_gt h hg
          Reader.feedFrom b (gapRun b i) ⟨off + (gapRun b i - i), .idle, st⟩
        else
          match Reader.step ⟨off, .idle, st⟩ b[i] with
          | .ok r' => Reader.feedFrom b (i + 1) r'
          | .error e => .error e
      | r =>
        match Reader.step r b[i] with
        | .ok r' => Reader.feedFrom b (i + 1) r'
        | .error e => .error e
    else
      match hs : Reader.slowRun b i r with
      | .ok (j, r') =>
        have hj : i + 1 ≤ j ∧ j ≤ b.size := by
          have := slowRun_le b i r hs
          have hn : special b[i]! = false := by simp_all [special, getElem!_pos]
          exact ⟨this.2.2 h hn, by omega⟩
        Reader.feedFrom b j r'
      | .error e => .error e
  else .ok r
termination_by b.size - i
decreasing_by all_goals omega

def Reader.feedFast (r : Reader) (b : ByteArray) : Except ReadError Reader :=
  match Reader.runString b 0 r with
  | .ok (j, r') => Reader.feedFrom b j r'
  | .error e => .error e

private theorem step_none {off : Nat} {u : Utf8.State} {S : Scan.State} {x : UInt8} (h : Utf8.step u x = none) :
    Reader.step ⟨off, u, S⟩ x = .error ⟨off, "not UTF-8"⟩ := by
  simp only [Reader.step, h]

private theorem step_pending {off : Nat} {u u' : Utf8.State} {S : Scan.State} {x : UInt8}
    (h : Utf8.step u x = some (u', none)) :
    Reader.step ⟨off, u, S⟩ x =
      if S.allows u' then .ok ⟨off + 1, u', S⟩ else .error ⟨off, "no text of this spelling goes on with this character"⟩ := by
  simp only [Reader.step, h]

private theorem step_char {off : Nat} {u u' : Utf8.State} {S : Scan.State} {x : UInt8} {c : Char}
    (h : Utf8.step u x = some (u', some c)) :
    Reader.step ⟨off, u, S⟩ x =
      match Scan.step S c with
      | some s => .ok ⟨off + 1, u', s⟩
      | none => .error ⟨off, "no text of this spelling goes on with this character"⟩ := by
  simp only [Reader.step, h]

private theorem allows_string {S : Scan.State} {sp : Spelling} {key : Bool} {held : String} {e : Scan.Escape}
    {o : Scan.Order} {u : Utf8.State} (hsp : S.spelling = sp) :
    ({ S with mode := .string key held e o } : Scan.State).allows u = allowsIn sp e o u := by
  obtain ⟨sp', budget, frames, result, mode⟩ := S
  simp only at hsp
  subst hsp
  cases u with
  | idle => rfl
  | pending bs lo hi r =>
    cases sp' <;> cases e <;> rfl

private theorem scan_step_string {S : Scan.State} {sp : Spelling} {key : Bool} {held : String} {e : Scan.Escape}
    {o : Scan.Order} {c : Char} (hsp : S.spelling = sp) (hc : isClose e c = false) :
    Scan.step { S with mode := .string key held e o } c =
      (Scan.strChar sp held e o c).map fun p => { S with mode := .string key p.1 p.2.1 p.2.2 } := by
  obtain ⟨sp', budget, frames, result, mode⟩ := S
  simp only at hsp
  subst hsp
  cases e with
  | none =>
    have hq : c ≠ '"' := by simpa [isClose] using hc
    simp [Scan.step, Scan.stepString, Scan.strStep, hq]
  | _ => simp [Scan.step, Scan.stepString, Scan.strStep]

private theorem strLoop_spec (b : ByteArray) (sp : Spelling) (i : Nat) (u : Utf8.State) (held : String)
    (e : Scan.Escape) (o : Scan.Order) :
    ∀ (S : Scan.State) (key : Bool) (off : Nat), S.spelling = sp →
      match strLoop b sp i u held e o with
      | .fail j bad =>
        (b.data.toList.drop i).foldlM Reader.step ⟨off, u, { S with mode := .string key held e o }⟩ =
          .error ⟨off + (j - i), msgOf bad⟩
      | .stop j u' held' e' o' =>
        ((b.data.toList.drop i).take (j - i)).foldlM Reader.step ⟨off, u, { S with mode := .string key held e o }⟩ =
          .ok ⟨off + (j - i), u', { S with mode := .string key held' e' o' }⟩ := by
  fun_induction strLoop b sp i u held e o with
  | case1 i u held e o h hu =>
    intro S key off hsp
    rw [drop_cons h, List.foldlM_cons, step_none hu]
    simp [msgOf]
    rfl
  | case2 i u held e o h u' hu ha ih =>
    intro S key off hsp
    have ih := ih S key (off + 1) hsp
    have hp := strLoop_pos b sp (i + 1) u' held e o
    have hstep : Reader.step ⟨off, u, { S with mode := .string key held e o }⟩ b[i] =
        .ok ⟨off + 1, u', { S with mode := .string key held e o }⟩ := by
      rw [step_pending hu, allows_string hsp, ite_eq_left ha]
    revert ih hp
    cases strLoop b sp (i + 1) u' held e o with
    | fail j bad =>
      intro ih hp
      dsimp only [StrEnd.pos] at hp ih ⊢
      rw [drop_cons h, List.foldlM_cons, hstep, show off + (j - i) = off + 1 + (j - (i + 1)) by omega]
      exact ih
    | stop j u'' held' e' o' =>
      intro ih hp
      dsimp only [StrEnd.pos] at hp ih ⊢
      rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hstep,
        show off + ((j - (i + 1)) + 1) = off + 1 + (j - (i + 1)) by omega]
      exact ih
  | case3 i u held e o h u' hu ha =>
    intro S key off hsp
    rw [drop_cons h, List.foldlM_cons, step_pending hu, allows_string hsp]
    simp [ha, msgOf]
    rfl
  | case4 i u held e o h u' c hu hc =>
    intro S key off hsp
    simp
    rfl
  | case5 i u held e o h u' c hu hc held' e' o' hs ih =>
    intro S key off hsp
    have ih := ih S key (off + 1) hsp
    have hp := strLoop_pos b sp (i + 1) u' held' e' o'
    have hstep : Reader.step ⟨off, u, { S with mode := .string key held e o }⟩ b[i] =
        .ok ⟨off + 1, u', { S with mode := .string key held' e' o' }⟩ := by
      rw [step_char hu, scan_step_string hsp (by simpa using hc), hs]
      rfl
    revert ih hp
    cases strLoop b sp (i + 1) u' held' e' o' with
    | fail j bad =>
      intro ih hp
      dsimp only [StrEnd.pos] at hp ih ⊢
      rw [drop_cons h, List.foldlM_cons, hstep, show off + (j - i) = off + 1 + (j - (i + 1)) by omega]
      exact ih
    | stop j u'' held'' e'' o'' =>
      intro ih hp
      dsimp only [StrEnd.pos] at hp ih ⊢
      rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hstep,
        show off + ((j - (i + 1)) + 1) = off + 1 + (j - (i + 1)) by omega]
      exact ih
  | case6 i u held e o h u' c hu hc hs =>
    intro S key off hsp
    rw [drop_cons h, List.foldlM_cons, step_char hu, scan_step_string hsp (by simpa using hc), hs]
    simp [msgOf]
    rfl
  | case7 i u held e o h =>
    intro S key off hsp
    simp
    rfl

private theorem runString_spec (b : ByteArray) (i : Nat) (r : Reader) :
    match Reader.runString b i r with
    | .ok (j, r') => ((b.data.toList.drop i).take (j - i)).foldlM Reader.step r = .ok r'
    | .error e => (b.data.toList.drop i).foldlM Reader.step r = .error e := by
  obtain ⟨off, u, st⟩ := r
  cases hm : st.mode
  case string key held e o =>
    have ht : takeHeld st = (held, { st with mode := .value }) := by simp [takeHeld, hm]
    have hS : ({ st with mode := .string key held e o } : Scan.State) = st := by
      cases st
      simp_all
    have hspec := strLoop_spec b st.spelling i u held e o st key off rfl
    rw [hS] at hspec
    simp only [Reader.runString, hm, ht]
    revert hspec
    cases strLoop b st.spelling i u held e o with
    | fail j bad => intro h; exact h
    | stop j u' held' e' o' => intro h; exact h
  all_goals
    simp only [Reader.runString, hm]
    simp
    rfl

private theorem slowRun_spec (b : ByteArray) (i : Nat) (r : Reader) :
    match Reader.slowRun b i r with
    | .ok (j, r') => ((b.data.toList.drop i).take (j - i)).foldlM Reader.step r = .ok r'
    | .error e => (b.data.toList.drop i).foldlM Reader.step r = .error e := by
  fun_induction Reader.slowRun b i r with
  | case1 i r h hs => simp; rfl
  | case2 i r h hs r' hstep ih =>
    have hp := @slowRun_le b (i + 1) r'
    revert ih hp
    cases Reader.slowRun b (i + 1) r' with
    | ok p =>
      obtain ⟨j, r''⟩ := p
      intro ih hp
      have hp := hp rfl
      dsimp only at ih ⊢
      rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hstep]
      exact ih
    | error e =>
      intro ih _
      dsimp only at ih ⊢
      rw [drop_cons h, List.foldlM_cons, hstep]
      exact ih
  | case3 i r h hs e hstep =>
    dsimp only
    rw [drop_cons h, List.foldlM_cons, hstep]
    rfl
  | case4 i r h => simp; rfl

private theorem step_gap {off : Nat} {st : Scan.State} {x : UInt8} (hx : gapByte x = true) (hg : gapMode st = true) :
    Reader.step ⟨off, .idle, st⟩ x = .ok ⟨off + 1, .idle, st⟩ := by
  have hx' : x.toNat = 32 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 13 := by
    simp only [gapByte, Bool.or_eq_true, beq_iff_eq] at hx
    omega
  have hlt : x.toNat < 0x80 := by omega
  have hu : Utf8.step .idle x = some (.idle, some (Char.ofNat x.toNat)) := by simp [Utf8.step, hlt]
  have hc : Scan.gap .any (Char.ofNat x.toNat) = true := by
    rcases hx' with h | h | h | h <;> rw [h] <;> decide
  rw [step_char hu]
  obtain ⟨sp, budget, frames, result, mode⟩ := st
  cases sp <;> cases mode <;> simp_all [gapMode, Scan.step, Scan.stepValue, Scan.stepKey, Scan.stepColon, Scan.stepAfter]

private theorem fold_gap : ∀ (xs : List UInt8) (off : Nat) (st : Scan.State), gapMode st = true →
    (∀ x ∈ xs, gapByte x = true) → xs.foldlM Reader.step ⟨off, .idle, st⟩ = .ok ⟨off + xs.length, .idle, st⟩
  | [], off, st, _, _ => by simp; rfl
  | x :: xs, off, st, hg, hx => by
    rw [List.foldlM_cons, step_gap (hx x (List.mem_cons_self ..)) hg]
    show xs.foldlM Reader.step ⟨off + 1, .idle, st⟩ = _
    rw [fold_gap xs (off + 1) st hg (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
    simp only [List.length_cons, Except.ok.injEq, ReaderState.mk.injEq, and_true]
    omega

private theorem fold_split (b : ByteArray) {i j : Nat} (hij : i ≤ j) (r : Reader) :
    (b.data.toList.drop i).foldlM Reader.step r =
      ((b.data.toList.drop i).take (j - i)).foldlM Reader.step r >>= fun r' =>
        (b.data.toList.drop j).foldlM Reader.step r' := by
  have hd : b.data.toList.drop j = (b.data.toList.drop i).drop (j - i) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hd, ← List.foldlM_append, List.take_append_drop]

private theorem fold_step {b : ByteArray} {i : Nat} (h : i < b.size) {r r' : Reader}
    (hs : Reader.step r b[i] = .ok r') :
    (b.data.toList.drop i).foldlM Reader.step r = (b.data.toList.drop (i + 1)).foldlM Reader.step r' := by
  rw [drop_cons h, List.foldlM_cons, hs]
  rfl

private theorem fold_step_error {b : ByteArray} {i : Nat} (h : i < b.size) {r : Reader} {e : ReadError}
    (hs : Reader.step r b[i] = .error e) : (b.data.toList.drop i).foldlM Reader.step r = .error e := by
  rw [drop_cons h, List.foldlM_cons, hs]
  rfl

private theorem feedFrom_eq (b : ByteArray) (i : Nat) (r : Reader) :
    Reader.feedFrom b i r = (b.data.toList.drop i).foldlM Reader.step r := by
  have hsize : b.size = b.data.toList.length := (Array.length_toList (xs := b.data)).symm
  fun_induction Reader.feedFrom b i r with
  | case1 i r h hq r' hstep j r'' hs hj ih =>
    rw [ih, fold_step h hstep]
    have hsp := runString_spec b (i + 1) r'
    rw [hs] at hsp
    rw [fold_split b hj.1 r', hsp]
    rfl
  | case2 i r h hq r' hstep e hs =>
    rw [fold_step h hstep]
    have hsp := runString_spec b (i + 1) r'
    rw [hs] at hsp
    exact hsp.symm
  | case3 i r h hq e hstep => exact (fold_step_error h hstep).symm
  | case4 i h hq0 hg0 off st hq hg hgm hj ih =>
    rw [ih]
    obtain ⟨k, hk, hk2, hall⟩ := gapRun_spec b i
    have hlen : ((b.data.toList.drop i).take k).length = k := by
      simp only [List.length_take, List.length_drop]
      omega
    rw [fold_split b (show i ≤ gapRun b i by omega) ⟨off, .idle, st⟩, hk, show i + k - i = k by omega,
      fold_gap _ off st hgm hall, hlen]
    rfl
  | case5 i h hq0 hg0 off st hq hg hgm r' hstep ih => rw [ih, fold_step h hstep]
  | case6 i h hq0 hg0 off st hq hg hgm e hstep => exact (fold_step_error h hstep).symm
  | case7 i h hq0 hg0 r hq hg hnot r' hstep ih => rw [ih, fold_step h hstep]
  | case8 i h hq0 hg0 r hq hg hnot e hstep => exact (fold_step_error h hstep).symm
  | case9 i r h hq hg j r'' hs hj ih =>
    rw [ih]
    have hsp := slowRun_spec b i r
    rw [hs] at hsp
    rw [fold_split b (by omega : i ≤ j) r, hsp]
    rfl
  | case10 i r h hq hg e hs =>
    have hsp := slowRun_spec b i r
    rw [hs] at hsp
    exact hsp.symm
  | case11 i r h =>
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

@[csimp] theorem Reader.feed_eq_feedFast : @Reader.feed = @Reader.feedFast := by
  funext r b
  rw [Reader.feed, byteArray_foldlM]
  unfold Reader.feedFast
  have hsp := runString_spec b 0 r
  revert hsp
  cases Reader.runString b 0 r with
  | ok p =>
    obtain ⟨j, r'⟩ := p
    intro hsp
    dsimp only at hsp ⊢
    have hs := fold_split b (Nat.zero_le j) r
    rw [List.drop_zero, Nat.sub_zero] at hs
    rw [List.drop_zero, Nat.sub_zero] at hsp
    rw [feedFrom_eq, hs, hsp]
    rfl
  | error e =>
    intro hsp
    dsimp only at hsp ⊢
    rw [List.drop_zero] at hsp
    exact hsp

end ExactJSON

end

@[expose] public section

namespace ExactJSON

@[export exactjson_value_read]
def Value.read (sp : Spelling) (maxDepth : Nat) (b : ByteArray) : Except ReadError Value :=
  Reader.feed (Reader.start sp maxDepth) b >>= Reader.finish

def ReadError.text (e : ReadError) : String := s!"at byte {e.offset}: {e.message}"

def lineStep (st : Array ByteArray × ByteArray) (x : UInt8) : Array ByteArray × ByteArray :=
  if x = 10 then (st.1.push st.2, .empty) else (st.1, st.2.push x)

def splitLines (b : ByteArray) : Option (Array ByteArray) :=
  let st := b.foldl lineStep (#[], .empty)
  if st.2.size = 0 then some st.1 else none

def readNumbered {α : Type} (read : ByteArray → Except ReadError α) : Nat → List ByteArray → Except String (List α)
  | _, [] => .ok []
  | n, l :: ls =>
    match read l with
    | .ok v => (v :: ·) <$> readNumbered read (n + 1) ls
    | .error e => .error s!"line {n}: {e.text}"

def Value.readLines (sp : Spelling) (maxDepth : Nat) (b : ByteArray) : Except String (Array Value) :=
  match splitLines b with
  | none => .error "the last line has no line feed at its end"
  | some lines => List.toArray <$> readNumbered (Value.read sp maxDepth) 1 lines.toList

end ExactJSON
