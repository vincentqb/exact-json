module

public import Solution.ExactJSON.Utf8
public import Solution.ExactJSON.Scanner
public import Solution.ExactJSON.Render

@[expose] public section

namespace ExactJSON

@[inline] def Scan.State.allows (s : Scan.State) : Utf8.State → Bool
  | .idle => true
  | .pending _ lo hi _ => Scan.stepRange s lo hi

/-- Why UTF-8 bytes stop at a byte that `Utf8.step` refuses from this state: no character begins with it, or it does not
go on with the character that the state holds the first bytes of. -/
def Utf8.State.refusal : Utf8.State → Refusal
  | .idle => .lead
  | .pending .. => .continuation

structure ReaderState where
  offset : Nat
  utf8 : Utf8.State
  scan : Scan.State

abbrev Reader : Type := ReaderState

def Reader.start (maxDepth : Nat) : Reader := ⟨0, .idle, Scan.start maxDepth⟩

/-- A byte. The state is taken apart before the scanner steps, so that the scanner's state is not shared, and the
scanner can update it in place; why a step would refuse is read before it, so that no state is used after the step
that takes it. -/
@[inline] def Reader.step (r : Reader) (x : UInt8) : Except ReadError Reader :=
  match r with
  | ⟨offset, utf8, scan⟩ =>
    let whyByte := utf8.refusal
    match Utf8.step utf8 x with
    | none => .error ⟨offset, whyByte.message⟩
    | some (u, none) =>
      if scan.allows u then .ok ⟨offset + 1, u, scan⟩
      else .error ⟨offset, (Scan.refusalRange scan).message⟩
    | some (u, some c) =>
      let whyChar := Scan.refusal scan c
      match Scan.step scan c with
      | some s => .ok ⟨offset + 1, u, s⟩
      | none => .error ⟨offset, whyChar.message⟩

def Reader.finish (r : Reader) : Except ReadError Value :=
  match r with
  | ⟨offset, utf8, scan⟩ =>
    match utf8, Scan.finish scan with
    | .idle, some v => .ok v
    | .idle, none => .error ⟨offset, Refusal.early.message⟩
    | .pending .., _ => .error ⟨offset, Refusal.inside.message⟩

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
  | .string _ held _ => (held, { st with mode := .value })
  | _ => ("", st)

@[inline] private def allowsIn (e : Scan.Escape) : Utf8.State → Bool
  | .idle => true
  | .pending _ lo hi _ =>
    match e with
    | .none => Scan.wide lo hi
    | _ => false

@[inline] private def isClose : Scan.Escape → Char → Bool
  | .none, c => c == '"'
  | _, _ => false

private inductive StrEnd where
  | fail (i : Nat) (x : UInt8) (u : Utf8.State) (held : String) (e : Scan.Escape)
  | stop (i : Nat) (u : Utf8.State) (held : String) (e : Scan.Escape)

private def strLoop (b : ByteArray) (i : Nat) (u : Utf8.State) (held : String) (e : Scan.Escape) : StrEnd :=
  if h : i < b.size then
    match Utf8.step u b[i] with
    | none => .fail i b[i] u held e
    | some (u', none) => if allowsIn e u' then strLoop b (i + 1) u' held e else .fail i b[i] u held e
    | some (u', some c) =>
      if isClose e c then .stop i u held e
      else
        match Scan.strChar held e c with
        | some (held', e') => strLoop b (i + 1) u' held' e'
        | none => .fail i b[i] u held e
  else .stop i u held e
termination_by b.size - i

private def StrEnd.pos : StrEnd → Nat
  | .fail i _ _ _ _ => i
  | .stop i _ _ _ => i

private theorem strLoop_pos (b : ByteArray) (i : Nat) (u : Utf8.State) (held : String) (e : Scan.Escape) :
    i ≤ (strLoop b i u held e).pos ∧ (strLoop b i u held e).pos ≤ max i b.size := by
  fun_induction strLoop b i u held e <;> simp_all [StrEnd.pos] <;> omega

private theorem usize_succ {i n : USize} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have hi : i.toNat < n.toNat := h
  have hs := n.toNat_lt_size
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; omega)]

/-- `strLoop` by `USize` indices, which the compiled code steps without boxing them: `n` is the size of `b`. -/
private def strLoopAt (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) (u : Utf8.State) (held : String)
    (e : Scan.Escape) : StrEnd :=
  if h : i < n then
    match Utf8.step u (b.uget i (hn ▸ h)) with
    | none => .fail i.toNat (b.uget i (hn ▸ h)) u held e
    | some (u', none) =>
      if allowsIn e u' then strLoopAt b n hn (i + 1) u' held e else .fail i.toNat (b.uget i (hn ▸ h)) u held e
    | some (u', some c) =>
      if isClose e c then .stop i.toNat u held e
      else
        match Scan.strChar held e c with
        | some (held', e') => strLoopAt b n hn (i + 1) u' held' e'
        | none => .fail i.toNat (b.uget i (hn ▸ h)) u held e
  else .stop i.toNat u held e
termination_by n.toNat - i.toNat
decreasing_by all_goals
  have hi : i.toNat < n.toNat := h
  have := usize_succ h
  omega

private theorem strLoopAt_eq (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) (u : Utf8.State)
    (held : String) (e : Scan.Escape) : strLoopAt b n hn i u held e = strLoop b i.toNat u held e := by
  fun_induction strLoopAt b n hn i u held e with
  | case1 i u held e h hu =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [strLoop, dite_eq_left hi, hx, hu]
  | case2 i u held e h u' hu ha ih =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [ih, usize_succ h, strLoop.eq_1 b i.toNat, dite_eq_left hi, hx, hu]
    simp only [ha, ite_true]
  | case3 i u held e h u' hu ha =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [strLoop, dite_eq_left hi, hx, hu]
    simp only [ha]
    rfl
  | case4 i u held e h u' c hu hc =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [strLoop, dite_eq_left hi, hx, hu]
    simp only [hc, ite_true]
  | case5 i u held e h u' c hu hc held' e' hs ih =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [ih, usize_succ h, strLoop.eq_1 b i.toNat, dite_eq_left hi, hx, hu]
    simp only [hc, hs]
    rfl
  | case6 i u held e h u' c hu hc hs =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [strLoop, dite_eq_left hi, hx, hu]
    simp only [hc, hs]
    rfl
  | case7 i u held e h =>
    have hi : ¬ i.toNat < b.size := fun h' => h (by rw [USize.lt_iff_toNat_lt, hn]; exact h')
    rw [strLoop, dite_eq_right hi]

/-- `strLoop` from `i`, by `USize` indices when `USize` counts the bytes of `b`, as it does every array in memory. -/
@[inline] private def strRun (b : ByteArray) (i : Nat) (u : Utf8.State) (held : String) (e : Scan.Escape) : StrEnd :=
  if h : b.size < USize.size ∧ i ≤ b.size then
    strLoopAt b b.usize (by rw [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat', ← USize.size_eq_two_pow,
      Nat.mod_eq_of_lt h.1]) i.toUSize u held e
  else strLoop b i u held e

private theorem strRun_eq (b : ByteArray) (i : Nat) (u : Utf8.State) (held : String) (e : Scan.Escape) :
    strRun b i u held e = strLoop b i u held e := by
  unfold strRun
  split
  · next h =>
    rw [strLoopAt_eq, Nat.toUSize, USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  · rfl

/-- Where a run of bytes ends: at an index, with the reader's state there; or at the error of a step. A run that
fails gives the step's error rather than the state before it, so that it does not keep that state while it steps. -/
private inductive Ran where
  | ok (j : Nat) (r : Reader)
  | stuck (e : ReadError)

private abbrev Runner : Type := ByteArray → Nat → Reader → Ran

private def Reader.runString (b : ByteArray) (i : Nat) (r : Reader) : Ran :=
  match r with
  | ⟨off, u, st⟩ =>
    match st.mode with
    | .string key _ e =>
      match takeHeld st with
      | (held, st') =>
        match strRun b i u held e with
        | .fail j x u' held' e' =>
          match Reader.step ⟨off + (j - i), u', { st' with mode := .string key held' e' }⟩ x with
          | .error err => .stuck err
          | .ok r' => .ok (j + 1) r'
        | .stop j u' held' e' => .ok j ⟨off + (j - i), u', { st' with mode := .string key held' e' }⟩
    | _ => .ok i ⟨off, u, st⟩

@[inline] private def gapMode (st : Scan.State) : Bool :=
  match st.mode with
  | .value | .key | .colon | .after => true
  | _ => false

private def Reader.slowRun (b : ByteArray) (i : Nat) (r : Reader) : Ran :=
  if h : i < b.size then
    if special b[i] then .ok i r
    else
      match Reader.step r b[i] with
      | .ok r' => Reader.slowRun b (i + 1) r'
      | .error e => .stuck e
  else .ok i r
termination_by b.size - i

/-- What a run from `i` in `b` from the state `r` says: the steps on its bytes go from `r` to the state where it
ends; or the steps on the bytes from `i` on stop at its error. -/
private def Runs (b : ByteArray) (i : Nat) (r : Reader) : Ran → Prop
  | .ok j r' => i ≤ j ∧ j ≤ max i b.size ∧ ((b.data.toList.drop i).take (j - i)).foldlM Reader.step r = .ok r'
  | .stuck e => (b.data.toList.drop i).foldlM Reader.step r = .error e

private def Sound (run : Runner) : Prop := ∀ b i r, Runs b i r (run b i r)

@[specialize] private def Reader.fuse (run : Runner) (b : ByteArray) (i : Nat) (r : Reader) :
    Except ReadError Reader :=
  if h : i < b.size then
    match run b i r with
    | .ok j r' =>
      if hj : i < j ∧ j ≤ b.size then Reader.fuse run b j r'
      else
        match Reader.step r' b[i] with
        | .ok r'' => Reader.fuse run b (i + 1) r''
        | .error e => .error e
    | .stuck e => .error e
  else .ok r
termination_by b.size - i
decreasing_by all_goals omega

@[inline] private def quoteRun : Runner := fun b i r =>
  if h : i < b.size then
    match Reader.step r b[i] with
    | .ok r' => Reader.runString b (i + 1) r'
    | .error e => .stuck e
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

/-- The reader's steps on all of `b`, a run of bytes at a time where it can take one at once: its state after them,
or the error of its step on the first byte that no text goes on with. -/
def Reader.feed (r : Reader) (b : ByteArray) : Except ReadError Reader :=
  match Reader.runString b 0 r with
  | .ok j r' => Reader.fuse dispatch b j r'
  | .stuck e => .error e

private theorem step_none {off : Nat} {u : Utf8.State} {S : Scan.State} {x : UInt8} (h : Utf8.step u x = none) :
    Reader.step ⟨off, u, S⟩ x = .error ⟨off, u.refusal.message⟩ := by
  simp only [Reader.step, h]

private theorem step_pending {off : Nat} {u u' : Utf8.State} {S : Scan.State} {x : UInt8}
    (h : Utf8.step u x = some (u', none)) :
    Reader.step ⟨off, u, S⟩ x =
      if S.allows u' then .ok ⟨off + 1, u', S⟩ else .error ⟨off, (Scan.refusalRange S).message⟩ := by
  simp only [Reader.step, h]

private theorem step_char {off : Nat} {u u' : Utf8.State} {S : Scan.State} {x : UInt8} {c : Char}
    (h : Utf8.step u x = some (u', some c)) :
    Reader.step ⟨off, u, S⟩ x =
      match Scan.step S c with
      | some s => .ok ⟨off + 1, u', s⟩
      | none => .error ⟨off, (Scan.refusal S c).message⟩ := by
  simp only [Reader.step, h]

private theorem allows_string {S : Scan.State} {key : Bool} {held : String} {e : Scan.Escape} {u : Utf8.State} :
    ({ S with mode := .string key held e } : Scan.State).allows u = allowsIn e u := by
  cases u with
  | idle => rfl
  | pending bs lo hi r => cases e <;> rfl

private theorem scan_step_string {S : Scan.State} {key : Bool} {held : String} {e : Scan.Escape} {c : Char}
    (hc : isClose e c = false) :
    Scan.step { S with mode := .string key held e } c =
      (Scan.strChar held e c).map fun p => { S with mode := .string key p.1 p.2 } := by
  obtain ⟨budget, frames, result, mode⟩ := S
  cases e with
  | none =>
    have hq : c ≠ '"' := by simpa [isClose] using hc
    simp [Scan.step, Scan.stepString, Scan.strStep, hq]
  | _ => simp [Scan.step, Scan.stepString, Scan.strStep]

private theorem strLoop_spec (b : ByteArray) (i : Nat) (u : Utf8.State) (held : String) (e : Scan.Escape) :
    ∀ (S : Scan.State) (key : Bool) (off : Nat),
      match strLoop b i u held e with
      | .fail j x u' held' e' =>
        (∃ h : j < b.size, b[j] = x) ∧
          ((b.data.toList.drop i).take (j - i)).foldlM Reader.step ⟨off, u, { S with mode := .string key held e }⟩ =
            .ok ⟨off + (j - i), u', { S with mode := .string key held' e' }⟩ ∧
          ∃ err, Reader.step ⟨off + (j - i), u', { S with mode := .string key held' e' }⟩ x = .error err
      | .stop j u' held' e' =>
        ((b.data.toList.drop i).take (j - i)).foldlM Reader.step ⟨off, u, { S with mode := .string key held e }⟩ =
          .ok ⟨off + (j - i), u', { S with mode := .string key held' e' }⟩ := by
  fun_induction strLoop b i u held e with
  | case1 i u held e h hu =>
    intro S key off
    refine ⟨⟨h, rfl⟩, by simp; rfl, ?_⟩
    rw [Nat.sub_self, Nat.add_zero, step_none hu]
    exact ⟨_, rfl⟩
  | case2 i u held e h u' hu ha ih =>
    intro S key off
    have ih := ih S key (off + 1)
    have hp := strLoop_pos b (i + 1) u' held e
    have hstep : Reader.step ⟨off, u, { S with mode := .string key held e }⟩ b[i] =
        .ok ⟨off + 1, u', { S with mode := .string key held e }⟩ := by
      rw [step_pending hu, allows_string, ite_eq_left ha]
    revert ih hp
    cases strLoop b (i + 1) u' held e with
    | fail j x u'' held' e' =>
      intro ih hp
      dsimp only [StrEnd.pos] at hp ih ⊢
      obtain ⟨hx, hf, err, he⟩ := ih
      rw [show off + 1 + (j - (i + 1)) = off + (j - i) by omega] at he
      refine ⟨hx, ?_, err, he⟩
      rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hstep,
        show off + ((j - (i + 1)) + 1) = off + 1 + (j - (i + 1)) by omega]
      exact hf
    | stop j u'' held' e' =>
      intro ih hp
      dsimp only [StrEnd.pos] at hp ih ⊢
      rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hstep,
        show off + ((j - (i + 1)) + 1) = off + 1 + (j - (i + 1)) by omega]
      exact ih
  | case3 i u held e h u' hu ha =>
    intro S key off
    refine ⟨⟨h, rfl⟩, by simp; rfl, ?_⟩
    rw [Nat.sub_self, Nat.add_zero, step_pending hu, allows_string]
    simp [ha]
  | case4 i u held e h u' c hu hc =>
    intro S key off
    simp
    rfl
  | case5 i u held e h u' c hu hc held' e' hs ih =>
    intro S key off
    have ih := ih S key (off + 1)
    have hp := strLoop_pos b (i + 1) u' held' e'
    have hstep : Reader.step ⟨off, u, { S with mode := .string key held e }⟩ b[i] =
        .ok ⟨off + 1, u', { S with mode := .string key held' e' }⟩ := by
      rw [step_char hu, scan_step_string (by simpa using hc), hs]
      rfl
    revert ih hp
    cases strLoop b (i + 1) u' held' e' with
    | fail j x u'' held'' e'' =>
      intro ih hp
      dsimp only [StrEnd.pos] at hp ih ⊢
      obtain ⟨hx, hf, err, he⟩ := ih
      rw [show off + 1 + (j - (i + 1)) = off + (j - i) by omega] at he
      refine ⟨hx, ?_, err, he⟩
      rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hstep,
        show off + ((j - (i + 1)) + 1) = off + 1 + (j - (i + 1)) by omega]
      exact hf
    | stop j u'' held'' e'' =>
      intro ih hp
      dsimp only [StrEnd.pos] at hp ih ⊢
      rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hstep,
        show off + ((j - (i + 1)) + 1) = off + 1 + (j - (i + 1)) by omega]
      exact ih
  | case6 i u held e h u' c hu hc hs =>
    intro S key off
    refine ⟨⟨h, rfl⟩, by simp; rfl, ?_⟩
    rw [Nat.sub_self, Nat.add_zero, step_char hu, scan_step_string (by simpa using hc), hs]
    exact ⟨_, rfl⟩
  | case7 i u held e h =>
    intro S key off
    simp
    rfl

private theorem runs_stay (b : ByteArray) (i : Nat) (r : Reader) : Runs b i r (.ok i r) :=
  ⟨Nat.le_refl i, by omega, by simp; rfl⟩

private theorem runs_stuck {b : ByteArray} {i : Nat} (h : i < b.size) {r : Reader} {e : ReadError}
    (hs : Reader.step r b[i] = .error e) : Runs b i r (.stuck e) := by
  show (b.data.toList.drop i).foldlM Reader.step r = .error e
  rw [drop_cons h, List.foldlM_cons, hs]
  rfl

private theorem take_drop (b : ByteArray) {i j : Nat} (hij : i ≤ j) :
    b.data.toList.drop i = (b.data.toList.drop i).take (j - i) ++ b.data.toList.drop j := by
  have := List.take_append_drop (j - i) (b.data.toList.drop i)
  rw [List.drop_drop, show i + (j - i) = j by omega] at this
  exact this.symm

/-- The steps on the bytes from `i` on, from `r`, are those up to `j` and then those from `j` on. -/
private theorem fold_split (b : ByteArray) {i j : Nat} (hij : i ≤ j) {r r' : Reader}
    (hf : ((b.data.toList.drop i).take (j - i)).foldlM Reader.step r = .ok r') {x : Except ReadError Reader}
    (h : (b.data.toList.drop j).foldlM Reader.step r' = x) : (b.data.toList.drop i).foldlM Reader.step r = x := by
  rw [take_drop b hij, List.foldlM_append, hf]
  exact h

private theorem fuse_ok {run : Runner} (hrun : Sound run) (b : ByteArray) (i : Nat) (r : Reader) :
    (b.data.toList.drop i).foldlM Reader.step r = Reader.fuse run b i r := by
  fun_induction Reader.fuse run b i r with
  | case1 i r h j r' hr hj ih =>
    have hs := hrun b i r
    rw [hr] at hs
    obtain ⟨-, -, hf⟩ := hs
    exact fold_split b (Nat.le_of_lt hj.1) hf ih
  | case2 i r h j r' hr hj r'' hstep ih =>
    have hs := hrun b i r
    rw [hr] at hs
    obtain ⟨h1, h2, hf⟩ := hs
    have hji : j = i := by omega
    subst hji
    rw [Nat.sub_self, List.take_zero, List.foldlM_nil] at hf
    cases hf
    refine fold_split b (Nat.le_succ j) ?_ ih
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
    exact runs_stuck h hstep
  | case4 i r h e hr =>
    have hs := hrun b i r
    rw [hr] at hs
    exact hs
  | case5 i r h =>
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl

private theorem step_gap {off : Nat} {st : Scan.State} {x : UInt8} (hx : gapByte x = true) (hg : gapMode st = true) :
    Reader.step ⟨off, .idle, st⟩ x = .ok ⟨off + 1, .idle, st⟩ := by
  have hx' : x.toNat = 32 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 13 := by
    simp only [gapByte, Bool.or_eq_true, beq_iff_eq] at hx
    omega
  have hlt : x.toNat < 0x80 := by omega
  have hu : Utf8.step .idle x = some (.idle, some (Char.ofNat x.toNat)) := by simp [Utf8.step, hlt]
  have hc : Scan.gap (Char.ofNat x.toNat) = true := by
    rcases hx' with h | h | h | h <;> rw [h] <;> decide
  rw [step_char hu]
  obtain ⟨budget, frames, result, mode⟩ := st
  cases mode <;> simp_all [gapMode, Scan.step, Scan.stepValue, Scan.stepKey, Scan.stepColon, Scan.stepAfter]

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
  case string key held e =>
    have ht : takeHeld st = (held, { st with mode := .value }) := by simp [takeHeld, hm]
    have hS : ({ st with mode := .string key held e } : Scan.State) = st := by
      cases st
      simp_all
    have hspec := strLoop_spec b i u held e st key off
    rw [hS] at hspec
    have hp := strLoop_pos b i u held e
    simp only [Reader.runString, hm, ht, strRun_eq]
    revert hspec hp
    cases strLoop b i u held e with
    | fail j x u' held' e' =>
      intro h hp
      dsimp only [StrEnd.pos] at hp
      obtain ⟨⟨hjb, hx⟩, hf, err, he⟩ := h
      have he' : Reader.step ⟨off + (j - i), u', { { st with mode := .value } with mode := .string key held' e' }⟩ x =
          .error err := he
      dsimp only
      rw [he']
      show (b.data.toList.drop i).foldlM Reader.step _ = .error err
      refine fold_split b hp.1 hf ?_
      rw [drop_cons hjb, List.foldlM_cons, hx, he]
      rfl
    | stop j u' held' e' => intro h hp; exact ⟨hp.1, hp.2, h⟩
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
    | stuck e =>
      intro ih
      show (b.data.toList.drop i).foldlM Reader.step r = .error e
      rw [drop_cons h, List.foldlM_cons, hstep]
      exact ih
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
      | stuck e =>
        intro h2
        show (b.data.toList.drop i).foldlM Reader.step r = .error e
        rw [drop_cons h, List.foldlM_cons, hs]
        exact h2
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

theorem Reader.feed_eq (r : Reader) (b : ByteArray) : Reader.feed r b = b.data.toList.foldlM Reader.step r := by
  unfold Reader.feed
  have hs := runString_sound b 0 r
  revert hs
  cases Reader.runString b 0 r with
  | ok j r' =>
    intro hs
    obtain ⟨-, -, hg⟩ := hs
    exact (fold_split b (Nat.zero_le j) hg (fuse_ok dispatch_sound b j r')).symm
  | stuck e =>
    intro hs
    exact hs.symm

end ExactJSON

end

@[expose] public section

namespace ExactJSON

/-- The reader of one JSON text, of a value nested at most `maxDepth` deep. -/
@[inline] def Value.reader (maxDepth : Nat) : ByteReader.{0} ReadError Value where
  State := Reader
  start := Reader.start maxDepth
  step := Reader.step
  feed := Reader.feed
  finish := Reader.finish
  feed_eq := Reader.feed_eq

end ExactJSON
