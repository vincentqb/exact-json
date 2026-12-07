module

public import ExactJSON.Utf8
public import ExactJSON.Scanner

@[expose] public section

namespace ExactJSON

universe u v w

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
    else .error ⟨r.offset, "no JSON text within the depth limit goes on with this character"⟩
  | some (u, some c) =>
    match Scan.step r.scan c with
    | some s => .ok ⟨r.offset + 1, u, s⟩
    | none => .error ⟨r.offset, "no JSON text within the depth limit goes on with this character"⟩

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

theorem ByteReader.reach_append {σ : Type v} {ε : Type w} {step : σ → UInt8 → Except ε σ} :
    ∀ {xs : List UInt8} {s s' : σ}, xs.foldlM step s = .ok s' → ∀ ys,
      ByteReader.reach step s (xs ++ ys) =
        ((ByteReader.reach step s' ys).1, (ByteReader.reach step s' ys).2.map (· + xs.length))
  | [], s, s', h, ys => by
    cases h
    simp
  | x :: xs, s, s', h, ys => by
    rw [List.foldlM_cons] at h
    cases hs : step s x with
    | error e => rw [hs] at h; cases h
    | ok s1 =>
      rw [hs] at h
      have h' : xs.foldlM step s1 = .ok s' := h
      simp only [List.cons_append, ByteReader.reach, hs, ByteReader.reach_append h' ys, List.length_cons]
      cases ByteReader.reach step s' ys with
      | mk c o => cases o <;> simp <;> omega

theorem ByteReader.reach_lt {σ : Type v} {ε : Type w} {step : σ → UInt8 → Except ε σ} :
    ∀ {xs : List UInt8} {s c : σ} {k : Nat}, ByteReader.reach step s xs = (c, some k) → k < xs.length
  | [], s, c, k, h => by simp [ByteReader.reach] at h
  | x :: xs, s, c, k, h => by
    simp only [ByteReader.reach] at h
    split at h
    · next s1 _ =>
      cases hr : ByteReader.reach step s1 xs with
      | mk c' o =>
        rw [hr] at h
        cases o with
        | none => simp at h
        | some k' =>
          simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
          have := ByteReader.reach_lt hr
          simp only [List.length_cons]
          omega
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      simp only [List.length_cons]
      omega

theorem ByteReader.reach_mapError {σ : Type v} {ε ε' : Type w} (step : σ → UInt8 → Except ε σ) (g : ε → ε') :
    ∀ (s : σ) (xs : List UInt8),
      ByteReader.reach (fun s x => (step s x).mapError g) s xs = ByteReader.reach step s xs
  | _, [] => rfl
  | s, x :: xs => by
    simp only [ByteReader.reach]
    cases step s x with
    | error e =>
      have : (Except.error e : Except ε σ).mapError g = .error (g e) := rfl
      simp only [this]
    | ok s' =>
      have : (Except.ok s' : Except ε σ).mapError g = .ok s' := rfl
      simp only [this, ByteReader.reach_mapError step g s' xs]

theorem foldlM_mapError {σ : Type v} {ε ε' : Type w} (step : σ → UInt8 → Except ε σ) (g : ε → ε') :
    ∀ (l : List UInt8) (s : σ), l.foldlM (fun r x => (step r x).mapError g) s = (l.foldlM step s).mapError g
  | [], _ => rfl
  | x :: l, s => by
    simp only [List.foldlM_cons]
    cases step s x with
    | error e => rfl
    | ok s' => exact foldlM_mapError step g l s'

theorem ByteReader.foldlM_eq_reach {σ : Type v} {ε : Type w} (step : σ → UInt8 → Except ε σ) :
    ∀ (s : σ) (xs : List UInt8), xs.foldlM step s =
      match ByteReader.reach step s xs with
      | (s', none) => .ok s'
      | (c, some k) => match xs[k]? with
        | some x => step c x
        | none => .ok c
  | s, [] => rfl
  | s, x :: xs => by
    rw [List.foldlM_cons]
    simp only [ByteReader.reach]
    cases hs : step s x with
    | error e => simp [hs]; rfl
    | ok s' =>
      simp only
      show xs.foldlM step s' = _
      rw [ByteReader.foldlM_eq_reach step s' xs]
      cases ByteReader.reach step s' xs with
      | mk c o => cases o <;> rfl

@[inline] def ByteReader.fold {ε : Type v} {β : Type w} (r : ByteReader.{u} ε β) (s : r.State) (b : ByteArray) :
    Except ε r.State :=
  match r.feed s b with
  | (s', none) => .ok s'
  | (c, some k) => if h : k < b.size then r.step c b[k] else .ok c

theorem ByteReader.fold_eq {ε : Type v} {β : Type w} (r : ByteReader.{u} ε β) (s : r.State) (b : ByteArray) :
    r.fold s b = b.foldlM r.step s := by
  rw [ByteReader.fold, r.feed_eq, byteArray_foldlM, ByteReader.foldlM_eq_reach]
  cases h : ByteReader.reach r.step s b.data.toList with
  | mk c o =>
    cases o with
    | none => rfl
    | some k =>
      have hk := ByteReader.reach_lt h
      have hk' : k < b.size := hk
      simp only [dite_eq_left hk']
      rw [List.getElem?_eq_getElem hk]
      rfl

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
  | fail (i : Nat) (x : UInt8) (u : Utf8.State) (held : String) (e : Scan.Escape) (o : Scan.Order)
  | stop (i : Nat) (u : Utf8.State) (held : String) (e : Scan.Escape) (o : Scan.Order)

private def strLoop (b : ByteArray) (sp : Spelling) (i : Nat) (u : Utf8.State) (held : String) (e : Scan.Escape)
    (o : Scan.Order) : StrEnd :=
  if h : i < b.size then
    match Utf8.step u b[i] with
    | none => .fail i b[i] u held e o
    | some (u', none) => if allowsIn sp e o u' then strLoop b sp (i + 1) u' held e o else .fail i b[i] u held e o
    | some (u', some c) =>
      if isClose e c then .stop i u held e o
      else
        match Scan.strChar sp held e o c with
        | some (held', e', o') => strLoop b sp (i + 1) u' held' e' o'
        | none => .fail i b[i] u held e o
  else .stop i u held e o
termination_by b.size - i

private def StrEnd.pos : StrEnd → Nat
  | .fail i _ _ _ _ _ => i
  | .stop i _ _ _ _ => i

private theorem strLoop_pos (b : ByteArray) (sp : Spelling) (i : Nat) (u : Utf8.State) (held : String)
    (e : Scan.Escape) (o : Scan.Order) :
    i ≤ (strLoop b sp i u held e o).pos ∧ (strLoop b sp i u held e o).pos ≤ max i b.size := by
  fun_induction strLoop b sp i u held e o <;> simp_all [StrEnd.pos] <;> omega

private inductive Ran where
  | ok (j : Nat) (r : Reader)
  | stuck (j : Nat) (r : Reader) (x : UInt8)

private abbrev Runner : Type := ByteArray → Nat → Reader → Ran

private def Reader.runString (b : ByteArray) (i : Nat) (r : Reader) : Ran :=
  match r with
  | ⟨off, u, st⟩ =>
    match st.mode with
    | .string key _ e o =>
      match takeHeld st with
      | (held, st') =>
        match strLoop b st'.spelling i u held e o with
        | .fail j x u' held' e' o' => .stuck j ⟨off + (j - i), u', { st' with mode := .string key held' e' o' }⟩ x
        | .stop j u' held' e' o' => .ok j ⟨off + (j - i), u', { st' with mode := .string key held' e' o' }⟩
    | _ => .ok i ⟨off, u, st⟩

@[inline] private def gapMode (st : Scan.State) : Bool :=
  match st.spelling, st.mode with
  | .any, .value | .any, .key | .any, .colon | .any, .after => true
  | _, _ => false

private def Reader.slowRun (b : ByteArray) (i : Nat) (r : Reader) : Ran :=
  if h : i < b.size then
    if special b[i] then .ok i r
    else
      match Reader.step r b[i] with
      | .ok r' => Reader.slowRun b (i + 1) r'
      | .error _ => .stuck i r b[i]
  else .ok i r
termination_by b.size - i

private def Runs (b : ByteArray) (i : Nat) (r : Reader) : Ran → Prop
  | .ok j r' => i ≤ j ∧ j ≤ max i b.size ∧ ((b.data.toList.drop i).take (j - i)).foldlM Reader.step r = .ok r'
  | .stuck j r' x => i ≤ j ∧ (∃ h : j < b.size, b[j] = x) ∧
      ((b.data.toList.drop i).take (j - i)).foldlM Reader.step r = .ok r' ∧ ∃ e, Reader.step r' x = .error e

private def Sound (run : Runner) : Prop := ∀ b i r, Runs b i r (run b i r)

private inductive Fed where
  | done (r : Reader)
  | stuck (j : Nat) (r : Reader)

@[specialize] private def Reader.fuse (run : Runner) (b : ByteArray) (i : Nat) (r : Reader) : Fed :=
  if h : i < b.size then
    match run b i r with
    | .ok j r' =>
      if hj : i < j ∧ j ≤ b.size then Reader.fuse run b j r'
      else
        match Reader.step r' b[i] with
        | .ok r'' => Reader.fuse run b (i + 1) r''
        | .error _ => .stuck i r'
    | .stuck j r' _ => .stuck j r'
  else .done r
termination_by b.size - i
decreasing_by all_goals omega

@[inline] private def quoteRun : Runner := fun b i r =>
  if h : i < b.size then
    match Reader.step r b[i] with
    | .ok r' => Reader.runString b (i + 1) r'
    | .error _ => .stuck i r b[i]
  else Reader.runString b i r

@[inline] private def gapSkip : Runner := fun b i r =>
  match r with
  | ⟨off, .idle, st⟩ =>
    if gapMode st then .ok (gapRun b i) ⟨off + (gapRun b i - i), .idle, st⟩ else .ok i ⟨off, .idle, st⟩
  | r => .ok i r

@[inline] private def dispatch : Runner := fun b i r =>
  if h : i < b.size then
    if b[i].toNat == 0x22 then quoteRun b i r
    else if gapByte b[i] then gapSkip b i r
    else Reader.slowRun b i r
  else .ok i r

@[inline] private def Reader.fedFrom (r : Reader) (b : ByteArray) : Fed :=
  match Reader.runString b 0 r with
  | .ok j r' => Reader.fuse dispatch b j r'
  | .stuck j r' _ => .stuck j r'

def Reader.feed (r : Reader) (b : ByteArray) : Reader × Option Nat :=
  match Reader.fedFrom r b with
  | .done r' => (r', none)
  | .stuck j r' => (r', some j)

private theorem step_none {off : Nat} {u : Utf8.State} {S : Scan.State} {x : UInt8} (h : Utf8.step u x = none) :
    Reader.step ⟨off, u, S⟩ x = .error ⟨off, "not UTF-8"⟩ := by
  simp only [Reader.step, h]

private theorem step_pending {off : Nat} {u u' : Utf8.State} {S : Scan.State} {x : UInt8}
    (h : Utf8.step u x = some (u', none)) :
    Reader.step ⟨off, u, S⟩ x =
      if S.allows u' then .ok ⟨off + 1, u', S⟩ else .error ⟨off, "no JSON text within the depth limit goes on with this character"⟩ := by
  simp only [Reader.step, h]

private theorem step_char {off : Nat} {u u' : Utf8.State} {S : Scan.State} {x : UInt8} {c : Char}
    (h : Utf8.step u x = some (u', some c)) :
    Reader.step ⟨off, u, S⟩ x =
      match Scan.step S c with
      | some s => .ok ⟨off + 1, u', s⟩
      | none => .error ⟨off, "no JSON text within the depth limit goes on with this character"⟩ := by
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
      | .fail j x u' held' e' o' =>
        (∃ h : j < b.size, b[j] = x) ∧
          ((b.data.toList.drop i).take (j - i)).foldlM Reader.step ⟨off, u, { S with mode := .string key held e o }⟩ =
            .ok ⟨off + (j - i), u', { S with mode := .string key held' e' o' }⟩ ∧
          ∃ err, Reader.step ⟨off + (j - i), u', { S with mode := .string key held' e' o' }⟩ x = .error err
      | .stop j u' held' e' o' =>
        ((b.data.toList.drop i).take (j - i)).foldlM Reader.step ⟨off, u, { S with mode := .string key held e o }⟩ =
          .ok ⟨off + (j - i), u', { S with mode := .string key held' e' o' }⟩ := by
  fun_induction strLoop b sp i u held e o with
  | case1 i u held e o h hu =>
    intro S key off hsp
    refine ⟨⟨h, rfl⟩, by simp; rfl, ?_⟩
    rw [Nat.sub_self, Nat.add_zero, step_none hu]
    exact ⟨_, rfl⟩
  | case2 i u held e o h u' hu ha ih =>
    intro S key off hsp
    have ih := ih S key (off + 1) hsp
    have hp := strLoop_pos b sp (i + 1) u' held e o
    have hstep : Reader.step ⟨off, u, { S with mode := .string key held e o }⟩ b[i] =
        .ok ⟨off + 1, u', { S with mode := .string key held e o }⟩ := by
      rw [step_pending hu, allows_string hsp, ite_eq_left ha]
    revert ih hp
    cases strLoop b sp (i + 1) u' held e o with
    | fail j x u'' held' e' o' =>
      intro ih hp
      dsimp only [StrEnd.pos] at hp ih ⊢
      obtain ⟨hx, hf, err, he⟩ := ih
      rw [show off + 1 + (j - (i + 1)) = off + (j - i) by omega] at he
      refine ⟨hx, ?_, err, he⟩
      rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hstep,
        show off + ((j - (i + 1)) + 1) = off + 1 + (j - (i + 1)) by omega]
      exact hf
    | stop j u'' held' e' o' =>
      intro ih hp
      dsimp only [StrEnd.pos] at hp ih ⊢
      rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hstep,
        show off + ((j - (i + 1)) + 1) = off + 1 + (j - (i + 1)) by omega]
      exact ih
  | case3 i u held e o h u' hu ha =>
    intro S key off hsp
    refine ⟨⟨h, rfl⟩, by simp; rfl, ?_⟩
    rw [Nat.sub_self, Nat.add_zero, step_pending hu, allows_string hsp]
    simp [ha]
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
    | fail j x u'' held'' e'' o'' =>
      intro ih hp
      dsimp only [StrEnd.pos] at hp ih ⊢
      obtain ⟨hx, hf, err, he⟩ := ih
      rw [show off + 1 + (j - (i + 1)) = off + (j - i) by omega] at he
      refine ⟨hx, ?_, err, he⟩
      rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hstep,
        show off + ((j - (i + 1)) + 1) = off + 1 + (j - (i + 1)) by omega]
      exact hf
    | stop j u'' held'' e'' o'' =>
      intro ih hp
      dsimp only [StrEnd.pos] at hp ih ⊢
      rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hstep,
        show off + ((j - (i + 1)) + 1) = off + 1 + (j - (i + 1)) by omega]
      exact ih
  | case6 i u held e o h u' c hu hc hs =>
    intro S key off hsp
    refine ⟨⟨h, rfl⟩, by simp; rfl, ?_⟩
    rw [Nat.sub_self, Nat.add_zero, step_char hu, scan_step_string hsp (by simpa using hc), hs]
    exact ⟨_, rfl⟩
  | case7 i u held e o h =>
    intro S key off hsp
    simp
    rfl

private theorem runs_stay (b : ByteArray) (i : Nat) (r : Reader) : Runs b i r (.ok i r) :=
  ⟨Nat.le_refl i, by omega, by simp; rfl⟩

private theorem runs_stuck {b : ByteArray} {i : Nat} (h : i < b.size) {r : Reader} {e : ReadError}
    (hs : Reader.step r b[i] = .error e) : Runs b i r (.stuck i r b[i]) :=
  ⟨Nat.le_refl i, ⟨h, rfl⟩, by simp; rfl, e, hs⟩

private theorem take_drop (b : ByteArray) {i j : Nat} (hij : i ≤ j) :
    b.data.toList.drop i = (b.data.toList.drop i).take (j - i) ++ b.data.toList.drop j := by
  have := List.take_append_drop (j - i) (b.data.toList.drop i)
  rw [List.drop_drop, show i + (j - i) = j by omega] at this
  exact this.symm

private theorem length_take_drop (b : ByteArray) {i j : Nat} (hj : j ≤ b.size) :
    ((b.data.toList.drop i).take (j - i)).length = j - i := by
  simp only [List.length_take, List.length_drop, Array.length_toList]
  show min (j - i) (b.size - i) = j - i
  omega

private def FedOk (r : Reader) (i : Nat) (xs : List UInt8) : Fed → Prop
  | .done r' => ByteReader.reach Reader.step r xs = (r', none)
  | .stuck j r' => i ≤ j ∧ ByteReader.reach Reader.step r xs = (r', some (j - i))

private theorem fedOk_split (b : ByteArray) {i j : Nat} (hij : i ≤ j) {r r' : Reader}
    (hf : ((b.data.toList.drop i).take (j - i)).foldlM Reader.step r = .ok r') (hj : j ≤ b.size) :
    ∀ (fd : Fed), FedOk r' j (b.data.toList.drop j) fd → FedOk r i (b.data.toList.drop i) fd
  | .done s, h => by
    show ByteReader.reach Reader.step r (b.data.toList.drop i) = (s, none)
    rw [take_drop b hij, ByteReader.reach_append hf, h]
    rfl
  | .stuck k s, h => by
    obtain ⟨hjk, h⟩ := h
    refine ⟨by omega, ?_⟩
    rw [take_drop b hij, ByteReader.reach_append hf, h, length_take_drop b hj]
    show (s, some (k - j + (j - i))) = (s, some (k - i))
    rw [show k - j + (j - i) = k - i by omega]

private theorem stuck_ok {b : ByteArray} {i j : Nat} {r r' : Reader} {x : UInt8} (hs : Runs b i r (.stuck j r' x)) :
    FedOk r i (b.data.toList.drop i) (.stuck j r') := by
  obtain ⟨hij, ⟨hjb, hx⟩, hf, e, he⟩ := hs
  refine ⟨hij, ?_⟩
  rw [take_drop b hij, ByteReader.reach_append hf, drop_cons hjb, hx, length_take_drop b (Nat.le_of_lt hjb)]
  simp [ByteReader.reach, he]

private theorem fuse_ok {run : Runner} (hrun : Sound run) (b : ByteArray) (i : Nat) (r : Reader) :
    FedOk r i (b.data.toList.drop i) (Reader.fuse run b i r) := by
  fun_induction Reader.fuse run b i r with
  | case1 i r h j r' hr hj ih =>
    have hs := hrun b i r
    rw [hr] at hs
    obtain ⟨-, -, hf⟩ := hs
    exact fedOk_split b (Nat.le_of_lt hj.1) hf hj.2 _ ih
  | case2 i r h j r' hr hj r'' hstep ih =>
    have hs := hrun b i r
    rw [hr] at hs
    obtain ⟨h1, h2, hf⟩ := hs
    have hji : j = i := by omega
    subst hji
    rw [Nat.sub_self, List.take_zero, List.foldlM_nil] at hf
    cases hf
    refine fedOk_split b (Nat.le_succ j) ?_ h _ ih
    rw [drop_cons h, show j + 1 - j = 1 by omega, List.take_succ_cons, List.take_zero, List.foldlM_cons, hstep]
    rfl
  | case3 i r h j r' hr hj e hstep =>
    have hs := hrun b i r
    rw [hr] at hs
    obtain ⟨h1, h2, hf⟩ := hs
    have hji : j = i := by omega
    subst hji
    rw [Nat.sub_self, List.take_zero, List.foldlM_nil] at hf
    cases hf
    exact stuck_ok (runs_stuck h hstep)
  | case4 i r h j r' x hr =>
    have hs := hrun b i r
    rw [hr] at hs
    exact stuck_ok hs
  | case5 i r h =>
    show ByteReader.reach Reader.step r (b.data.toList.drop i) = (r, none)
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl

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

private theorem gapSkip_sound : Sound gapSkip := by
  intro b i r
  obtain ⟨off, u, st⟩ := r
  cases u with
  | idle =>
    show Runs b i _ (if gapMode st then .ok (gapRun b i) ⟨off + (gapRun b i - i), .idle, st⟩
      else .ok i ⟨off, .idle, st⟩)
    split
    · next hg =>
      obtain ⟨k, hk, hk2, hall⟩ := gapRun_spec b i
      have hlen : ((b.data.toList.drop i).take k).length = k := by
        simp only [List.length_take, List.length_drop, Array.length_toList]
        show min k (b.size - i) = k
        omega
      refine ⟨by omega, by omega, ?_⟩
      rw [hk, show i + k - i = k by omega, fold_gap _ off st hg hall, hlen]
    · exact runs_stay b i _
  | pending bs lo hi c => exact runs_stay b i _

private theorem runString_sound : Sound Reader.runString := by
  intro b i r
  obtain ⟨off, u, st⟩ := r
  cases hm : st.mode
  case string key held e o =>
    have ht : takeHeld st = (held, { st with mode := .value }) := by simp [takeHeld, hm]
    have hS : ({ st with mode := .string key held e o } : Scan.State) = st := by
      cases st
      simp_all
    have hspec := strLoop_spec b st.spelling i u held e o st key off rfl
    rw [hS] at hspec
    have hp := strLoop_pos b st.spelling i u held e o
    simp only [Reader.runString, hm, ht]
    revert hspec hp
    cases strLoop b st.spelling i u held e o with
    | fail j x u' held' e' o' =>
      intro h hp
      obtain ⟨hx, hf, err, he⟩ := h
      exact ⟨hp.1, hx, hf, err, he⟩
    | stop j u' held' e' o' => intro h hp; exact ⟨hp.1, hp.2, h⟩
  all_goals
    simp only [Reader.runString, hm]
    exact runs_stay b i _

private theorem slowRun_sound : Sound Reader.slowRun := by
  intro b i r
  fun_induction Reader.slowRun b i r with
  | case1 i r h hs => exact runs_stay b i r
  | case2 i r h hs r' hstep ih =>
    revert ih
    cases Reader.slowRun b (i + 1) r' with
    | ok j r'' =>
      intro ih
      obtain ⟨h1, h2, hg⟩ := ih
      refine ⟨by omega, by omega, ?_⟩
      rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hstep]
      exact hg
    | stuck j r'' x =>
      intro ih
      obtain ⟨h1, hx, hg, err, he⟩ := ih
      refine ⟨by omega, hx, ?_, err, he⟩
      rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hstep]
      exact hg
  | case3 i r h hs e hstep => exact runs_stuck h hstep
  | case4 i r h => exact runs_stay b i r

private theorem quoteRun_sound : Sound quoteRun := by
  intro b i r
  unfold quoteRun
  split
  · next h =>
    cases hs : Reader.step r b[i] with
    | error e => exact runs_stuck h hs
    | ok r' =>
      show Runs b i r (Reader.runString b (i + 1) r')
      have h2 := runString_sound b (i + 1) r'
      revert h2
      cases Reader.runString b (i + 1) r' with
      | ok j r'' =>
        intro h2
        obtain ⟨hj1, hj2, hg⟩ := h2
        refine ⟨by omega, by omega, ?_⟩
        rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hs]
        exact hg
      | stuck j r'' x =>
        intro h2
        obtain ⟨hj1, hx, hg, err, he⟩ := h2
        refine ⟨by omega, hx, ?_, err, he⟩
        rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hs]
        exact hg
  · exact runString_sound b i r

private theorem dispatch_sound : Sound dispatch := by
  intro b i r
  unfold dispatch
  split
  · split
    · exact quoteRun_sound b i r
    · split
      · exact gapSkip_sound b i r
      · exact slowRun_sound b i r
  · exact runs_stay b i r

private theorem fedFrom_ok (r : Reader) (b : ByteArray) : FedOk r 0 b.data.toList (Reader.fedFrom r b) := by
  unfold Reader.fedFrom
  have hs := runString_sound b 0 r
  revert hs
  cases Reader.runString b 0 r with
  | ok j r' =>
    intro hs
    obtain ⟨-, hj, hg⟩ := hs
    have := fedOk_split b (Nat.zero_le j) hg (by omega) _ (fuse_ok dispatch_sound b j r')
    rw [List.drop_zero] at this
    exact this
  | stuck j r' x =>
    intro hs
    have := stuck_ok hs
    rw [List.drop_zero] at this
    exact this

theorem Reader.feed_eq (r : Reader) (b : ByteArray) :
    Reader.feed r b = ByteReader.reach Reader.step r b.data.toList := by
  unfold Reader.feed
  have h := fedFrom_ok r b
  revert h
  cases Reader.fedFrom r b with
  | done r' => intro h; exact h.symm
  | stuck j r' => intro h; rw [h.2, Nat.sub_zero]

end ExactJSON

end

@[expose] public section

namespace ExactJSON

@[inline] def Value.readerIn (sp : Spelling) (maxDepth : Nat) : ByteReader.{0} ReadError Value where
  State := Reader
  start := Reader.start sp maxDepth
  step := Reader.step
  feed := Reader.feed
  finish := Reader.finish
  feed_eq := Reader.feed_eq

def Value.readIn (sp : Spelling) (maxDepth : Nat) (b : ByteArray) : Except ReadError Value :=
  (Value.readerIn sp maxDepth).fold (Reader.start sp maxDepth) b >>= Reader.finish

theorem Value.readIn_eq (sp : Spelling) (maxDepth : Nat) (b : ByteArray) :
    Value.readIn sp maxDepth b = b.foldlM Reader.step (Reader.start sp maxDepth) >>= Reader.finish :=
  congrArg (· >>= Reader.finish) (ByteReader.fold_eq (Value.readerIn sp maxDepth) (Reader.start sp maxDepth) b)

/-- The reader of one JSON text, of a value nested at most `maxDepth` deep. -/
@[inline] def Value.reader (maxDepth : Nat) : ByteReader.{0} ReadError Value := Value.readerIn .any maxDepth

/-- Reads one JSON text, of a value nested at most `maxDepth` deep. -/
def Value.read (maxDepth : Nat) (b : ByteArray) : Except ReadError Value := Value.readIn .any maxDepth b

/-- The first index at which `a` and `b` differ, or the size of the shorter when one begins the other. -/
def firstDifference (a b : ByteArray) : Nat :=
  go 0
where
  go (i : Nat) : Nat :=
    if h : i < a.size ∧ i < b.size then (if a[i] = b[i] then go (i + 1) else i) else i
  termination_by a.size - i

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- A byte as an error message shows it: a printable ASCII character quoted, any other byte in hexadecimal. -/
def describeByte (x : UInt8) : String :=
  if 0x20 ≤ x ∧ x < 0x7F then s!"'{Char.ofNat x.toNat}'"
  else s!"the byte 0x{hexDigit (x.toNat / 16)}{hexDigit (x.toNat % 16)}"

/-- How `b` fails to be the canonical text `c`: at their first byte that differs. -/
def notCanonical (c b : ByteArray) : ReadError :=
  let i := firstDifference c b
  ⟨i, if h : i < c.size then
      (if i < b.size then s!"not canonical: the canonical text has {describeByte c[i]} here"
        else "not canonical: the canonical text goes on here")
    else "not canonical: the canonical text ends here"⟩

/-- Reads the canonical text of a value: any JSON text is read, and it must then be the rendering of its value. A
text that is not canonical is refused at its first byte that differs from the canonical text. -/
def Value.readCanonical (maxDepth : Nat) (b : ByteArray) : Except ReadError Value := do
  let v ← Value.read maxDepth b
  let c := v.render.toUTF8
  if c = b then return v else throw (notCanonical c b)

def ReadError.text (e : ReadError) : String := s!"at byte {e.offset}: {e.message}"

def LinesError.text {ε : Type} (text : ε → String) : LinesError ε → String
  | .line i e => s!"line {i + 1}: {text e}"
  | .unended => "the last line has no line feed at its end"

end ExactJSON
