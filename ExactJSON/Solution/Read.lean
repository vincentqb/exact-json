module

public import ExactJSON.Solution.Ascii
public import ExactJSON.Solution.Utf8
public import ExactJSON.Solution.Scanner
public import ExactJSON.Solution.Render

@[expose] public section

namespace ExactJSON

@[inline] def Scan.State.allows (s : Scan.State) : Utf8.State → Bool
  | .idle => true
  | .pending _ lo hi _ => Scan.stepRange s lo hi

def Utf8.State.refusal : Utf8.State → Refusal
  | .idle => .lead
  | .pending .. => .continuation

structure ReaderState where
  offset : Nat
  utf8 : Utf8.State
  scan : Scan.State

abbrev Reader : Type := ReaderState

def Reader.start (maxDepth : Nat) : Reader := ⟨0, .idle, Scan.start maxDepth⟩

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

private theorem drop_cons {b : ByteArray} {i : Nat} (h : i < b.size) :
    b.data.toList.drop i = b[i] :: b.data.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  rfl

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

@[inline] private def plainByte (x : UInt8) : Bool := 0x20 ≤ x && x < 0x80 && x != 0x22 && x != 0x5C

private theorem plainByte_spec {x : UInt8} (h : plainByte x = true) :
    x.toNat < 0x80 ∧ 0x20 ≤ x.toNat ∧ x.toNat ≠ 0x22 ∧ x.toNat ≠ 0x5C := by
  simp only [plainByte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨UInt8.lt_iff_toNat_lt.mp h2, UInt8.le_iff_toNat_le.mp h1, fun e => h3 (UInt8.toNat_inj.mp e),
    fun e => h4 (UInt8.toNat_inj.mp e)⟩

private theorem plain_char {x : UInt8} (h : plainByte x = true) :
    (Char.ofNat x.toNat == '"') = false ∧ Char.ofNat x.toNat ≠ '\\' ∧ ¬ (Char.ofNat x.toNat).toNat < 0x20 := by
  obtain ⟨h1, h2, h3, h4⟩ := plainByte_spec h
  have hv : x.toNat.isValidChar := by unfold Nat.isValidChar; omega
  have hc : (Char.ofNat x.toNat).toNat = x.toNat := by simp [Char.ofNat, hv, Char.ofNatAux, Char.toNat]
  refine ⟨?_, fun e => h4 (by rw [← hc, e]; rfl), by omega⟩
  rw [beq_eq_false_iff_ne]
  exact fun e => h3 (by rw [← hc, e]; rfl)

private def plainEnd (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then (if plainByte b[i] then plainEnd b (i + 1) else i) else i
termination_by b.size - i

private theorem plainEnd_spec (b : ByteArray) (i : Nat) :
    i ≤ plainEnd b i ∧ plainEnd b i ≤ max i b.size ∧
      ∀ k (hk : k < b.size), i ≤ k → k < plainEnd b i → plainByte b[k] = true := by
  fun_induction plainEnd b i with
  | case1 i h hp ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by omega, by omega, fun k hk hik hkj => ?_⟩
    rcases Nat.eq_or_lt_of_le hik with rfl | hlt
    · exact hp
    · exact h3 k hk hlt hkj
  | case2 i h hp => exact ⟨Nat.le_refl _, by omega, fun k _ h1 h2 => absurd h2 (by omega)⟩
  | case3 i h => exact ⟨Nat.le_refl _, by omega, fun k _ h1 h2 => absurd h2 (by omega)⟩

private theorem plainEnd_lt {b : ByteArray} {i : Nat} (h : i < b.size) (hp : plainByte b[i] = true) :
    i < plainEnd b i := by
  rw [plainEnd, dite_eq_left h, ite_eq_left hp]
  have := (plainEnd_spec b (i + 1)).1
  omega

private theorem extract_list (b : ByteArray) (i j : Nat) : b.extract i j = ⟨⟨(b.data.toList.drop i).take (j - i)⟩⟩ := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp

private theorem plain_ascii (b : ByteArray) (i : Nat) :
    ∀ x ∈ (b.data.toList.drop i).take (plainEnd b i - i), x.toNat < 0x80 := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨h1, h2, h3⟩ := plainEnd_spec b i
  simp only [List.length_take, List.length_drop, Array.length_toList] at hm
  have hk : i + m < b.size := by
    have : b.data.size = b.size := rfl
    omega
  have := plainByte_spec (h3 (i + m) hk (by omega) (by omega))
  simp only [List.getElem_take, List.getElem_drop, Array.getElem_toList]
  exact this.1

private theorem strLoop_plain_step {b : ByteArray} {i : Nat} (h : i < b.size) (hp : plainByte b[i] = true)
    (held : String) :
    strLoop b i .idle held .none = strLoop b (i + 1) .idle (held.push (Char.ofNat b[i].toNat)) .none := by
  obtain ⟨c1, c2, c3⟩ := plain_char hp
  have h1 := (plainByte_spec hp).1
  rw [strLoop, dite_eq_left h]
  simp only [Utf8.step, h1, ite_true, isClose, c1, Bool.false_eq_true, ite_false, Scan.strChar, c2, c3]

private def pushAll (xs : List UInt8) (held : String) : String := xs.foldl (fun s x => s.push (Char.ofNat x.toNat)) held

private theorem strLoop_plain (b : ByteArray) (i : Nat) (held : String) :
    strLoop b i .idle held .none =
      strLoop b (plainEnd b i) .idle (pushAll ((b.data.toList.drop i).take (plainEnd b i - i)) held) .none := by
  fun_induction plainEnd b i generalizing held with
  | case1 i h hp ih =>
    rw [strLoop_plain_step h hp, ih, drop_cons h]
    have := (plainEnd_spec b (i + 1)).1
    rw [show plainEnd b (i + 1) - i = plainEnd b (i + 1) - (i + 1) + 1 by omega, List.take_succ_cons]
    rfl
  | case2 i h hp => simp; rfl
  | case3 i h => simp; rfl

private def plainEndAt (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) : USize :=
  if h : i < n then (if plainByte (b.uget i (hn ▸ h)) then plainEndAt b n hn (i + 1) else i) else i
termination_by n.toNat - i.toNat
decreasing_by
  have hi : i.toNat < n.toNat := h
  have := usize_succ h
  omega

private theorem plainEndAt_eq (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) :
    (plainEndAt b n hn i).toNat = plainEnd b i.toNat := by
  fun_induction plainEndAt b n hn i with
  | case1 i h hp ih =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [ih, usize_succ h, plainEnd.eq_1 b i.toNat, dite_eq_left hi, hx, ite_eq_left hp]
  | case2 i h hp =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [plainEnd, dite_eq_left hi, hx, ite_eq_right hp]
  | case3 i h =>
    have hi : ¬ i.toNat < b.size := fun h' => h (by rw [USize.lt_iff_toNat_lt, hn]; exact h')
    rw [plainEnd, dite_eq_right hi]

private theorem plainAt_valid (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) :
    (b.extract i.toNat (plainEndAt b n hn i).toNat).IsValidUTF8 := by
  rw [plainEndAt_eq, extract_list]
  exact Ascii.valid (plain_ascii b i.toNat)

@[inline] private def plainStrAt (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) : String :=
  String.ofByteArray (b.extract i.toNat (plainEndAt b n hn i).toNat) (plainAt_valid b n hn i)

@[inline] private def quiet : Utf8.State → Scan.Escape → Bool
  | .idle, .none => true
  | _, _ => false

@[inline] private def glue (held s : String) : String := if held.isEmpty then s else held ++ s

private theorem glue_eq (held s : String) : glue held s = held ++ s := by
  unfold glue
  split
  · next h =>
    have : held = "" := String.isEmpty_iff.mp h
    rw [this, String.empty_append]
  · rfl

private def strLoopAt (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) (u : Utf8.State) (held : String)
    (e : Scan.Escape) : StrEnd :=
  if h : i < n then
    if _hq : quiet u e && plainByte (b.uget i (hn ▸ h)) then
      strLoopAt b n hn (plainEndAt b n hn i) .idle (glue held (plainStrAt b n hn i)) .none
    else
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
  first
  | have hi : i.toNat < n.toNat := h
    have := usize_succ h
    omega
  | have hi : i.toNat < b.size := hn ▸ h
    have hp : plainByte b[i.toNat] = true := ((Bool.and_eq_true _ _).mp _hq).2
    have h1 := plainEnd_lt hi hp
    rw [plainEndAt_eq]
    omega

private theorem strLoopAt_eq (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) (u : Utf8.State)
    (held : String) (e : Scan.Escape) : strLoopAt b n hn i u held e = strLoop b i.toNat u held e := by
  fun_induction strLoopAt b n hn i u held e with
  | case1 i u held e h hq ih =>
    have hi : i.toNat < b.size := hn ▸ h
    obtain ⟨hq1, hp⟩ := (Bool.and_eq_true _ _).mp hq
    obtain ⟨rfl, rfl⟩ : u = .idle ∧ e = .none := by
      cases u <;> cases e <;> simp_all [quiet]
    rw [ih, strLoop_plain b i.toNat held]
    congr 1
    · exact plainEndAt_eq b n hn i
    · rw [glue_eq, pushAll, Ascii.foldl_push (plain_ascii b i.toNat) held (Ascii.valid (plain_ascii b i.toNat))]
      apply String.toByteArray_inj.mp
      show held.toByteArray ++ b.extract _ _ = held.toByteArray ++ _
      rw [plainEndAt_eq, extract_list]
  | case2 i u held e h _ hu =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [strLoop, dite_eq_left hi, hx, hu]
  | case3 i u held e h _ u' hu ha ih =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [ih, usize_succ h, strLoop.eq_1 b i.toNat, dite_eq_left hi, hx, hu]
    simp only [ha, ite_true]
  | case4 i u held e h _ u' hu ha =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [strLoop, dite_eq_left hi, hx, hu]
    simp only [ha]
    rfl
  | case5 i u held e h _ u' c hu hc =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [strLoop, dite_eq_left hi, hx, hu]
    simp only [hc, ite_true]
  | case6 i u held e h _ u' c hu hc held' e' hs ih =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [ih, usize_succ h, strLoop.eq_1 b i.toNat, dite_eq_left hi, hx, hu]
    simp only [hc, hs]
    rfl
  | case7 i u held e h _ u' c hu hc hs =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx : b[i.toNat] = b.uget i (hn ▸ h) := rfl
    rw [strLoop, dite_eq_left hi, hx, hu]
    simp only [hc, hs]
    rfl
  | case8 i u held e h =>
    have hi : ¬ i.toNat < b.size := fun h' => h (by rw [USize.lt_iff_toNat_lt, hn]; exact h')
    rw [strLoop, dite_eq_right hi]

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

private inductive Ran where
  | ok (j : Nat) (r : Reader)
  | stuck (e : ReadError)

private abbrev Runner : Type := ByteArray → Nat → Reader → Ran

@[inline] private def Reader.runString (b : ByteArray) (i : Nat) (r : Reader) : Ran :=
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

@[inline] private def stringMode (st : Scan.State) : Bool :=
  match st.mode with
  | .string .. => true
  | _ => false

@[inline] private def token (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) (st : Scan.State)
    (key : Bool) : Option (USize × Scan.State) :=
  if hj : plainEndAt b n hn (i + 1) < n then
    if b.uget (plainEndAt b n hn (i + 1)) (hn ▸ hj) == 0x22 then
      (Scan.closeString { st with mode := .string key (plainStrAt b n hn (i + 1)) .none } key
        (plainStrAt b n hn (i + 1))).map fun st' => (plainEndAt b n hn (i + 1) + 1, st')
    else none
  else none

@[inline] private def tokenFor (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) (st : Scan.State) :
    Option (USize × Scan.State) :=
  match st.mode with
  | .key => token b n hn i st true
  | .value => token b n hn i st false
  | _ => none

private def laneAt (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) (off : Nat) (st : Scan.State) :
    Ran :=
  if h : i < n then
    if b.uget i (hn ▸ h) < 0x80 then
      match (if b.uget i (hn ▸ h) == 0x22 then tokenFor b n hn i st else none) with
      | some (j, st') =>
        if _hj : i < j ∧ j ≤ n then laneAt b n hn j (off + (j.toNat - i.toNat)) st' else .ok i.toNat ⟨off, .idle, st⟩
      | none =>
        match Scan.step st (Char.ofNat (b.uget i (hn ▸ h)).toNat) with
        | some st' =>
          if stringMode st' then .ok (i.toNat + 1) ⟨off + 1, .idle, st'⟩ else laneAt b n hn (i + 1) (off + 1) st'
        | none => .ok i.toNat ⟨off, .idle, st⟩
    else .ok i.toNat ⟨off, .idle, st⟩
  else .ok i.toNat ⟨off, .idle, st⟩
termination_by n.toNat - i.toNat
decreasing_by all_goals
  first
  | have := usize_succ h
    have : i.toNat < n.toNat := h
    omega
  | have : i.toNat < j.toNat := _hj.1
    have : j.toNat ≤ n.toNat := _hj.2
    omega

@[inline] private def laneRun : Runner := fun b i r =>
  match r with
  | ⟨off, .idle, st⟩ =>
    if h : b.size < USize.size ∧ i ≤ b.size then
      laneAt b b.usize (by rw [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat', ← USize.size_eq_two_pow,
        Nat.mod_eq_of_lt h.1]) i.toUSize off st
    else .ok i ⟨off, .idle, st⟩
  | r => .ok i r

@[inline] private def dispatch : Runner := fun b i r =>
  match r with
  | ⟨_, .idle, st⟩ => if stringMode st then Reader.runString b i r else laneRun b i r
  | _ => Reader.runString b i r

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

private theorem runs_step {b : ByteArray} {i : Nat} (h : i < b.size) {r r' : Reader}
    (hs : Reader.step r b[i] = .ok r') {res : Ran} (hr : Runs b (i + 1) r' res) : Runs b i r res := by
  cases res with
  | ok j r'' =>
    obtain ⟨h1, h2, hg⟩ := hr
    refine ⟨by omega, by omega, ?_⟩
    rw [drop_cons h, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldlM_cons, hs]
    exact hg
  | stuck e =>
    show (b.data.toList.drop i).foldlM Reader.step r = .error e
    rw [drop_cons h, List.foldlM_cons, hs]
    exact hr

private theorem runs_trans {b : ByteArray} {i j : Nat} (hij : i ≤ j) (hj : j ≤ b.size) {r r' : Reader}
    (hf : ((b.data.toList.drop i).take (j - i)).foldlM Reader.step r = .ok r') {res : Ran} (hr : Runs b j r' res) :
    Runs b i r res := by
  cases res with
  | ok k r'' =>
    obtain ⟨h1, h2, hg⟩ := hr
    refine ⟨by omega, by omega, ?_⟩
    have hlen : ((b.data.toList.drop i).take (j - i)).length = j - i := by
      simp only [List.length_take, List.length_drop, Array.length_toList]
      show min (j - i) (b.size - i) = j - i
      omega
    have hsplit : (b.data.toList.drop i).take (k - i) =
        (b.data.toList.drop i).take (j - i) ++ (b.data.toList.drop j).take (k - j) := by
      rw [take_drop b hij, List.take_append, hlen, List.take_of_length_le (by rw [hlen]; omega),
        show k - i - (j - i) = k - j by omega, ← take_drop b hij]
    rw [hsplit, List.foldlM_append, hf]
    exact hg
  | stuck e => exact fold_split b hij hf hr

private theorem utf8_ascii {x : UInt8} (h : x.toNat < 0x80) :
    Utf8.step .idle x = some (.idle, some (Char.ofNat x.toNat)) := by
  simp [Utf8.step, h]

private theorem step_plain {b : ByteArray} {k : Nat} (h : k < b.size) (hp : plainByte b[k] = true) (off : Nat)
    (S : Scan.State) (key : Bool) (held : String) :
    Reader.step ⟨off, .idle, { S with mode := .string key held .none }⟩ b[k] =
      .ok ⟨off + 1, .idle, { S with mode := .string key (held.push (Char.ofNat b[k].toNat)) .none }⟩ := by
  obtain ⟨c1, c2, c3⟩ := plain_char hp
  rw [step_char (utf8_ascii (plainByte_spec hp).1), scan_step_string (by simpa [isClose] using c1)]
  simp only [Scan.strChar, c2, c3, ite_false, Option.map_some]

private theorem fold_plain (b : ByteArray) (k : Nat) (off : Nat) (S : Scan.State) (key : Bool) (held : String) :
    ((b.data.toList.drop k).take (plainEnd b k - k)).foldlM Reader.step
        ⟨off, .idle, { S with mode := .string key held .none }⟩ =
      .ok ⟨off + (plainEnd b k - k), .idle,
        { S with mode := .string key (pushAll ((b.data.toList.drop k).take (plainEnd b k - k)) held) .none }⟩ := by
  fun_induction plainEnd b k generalizing off held with
  | case1 k h hp ih =>
    have hpe := (plainEnd_spec b (k + 1)).1
    rw [drop_cons h, show plainEnd b (k + 1) - k = plainEnd b (k + 1) - (k + 1) + 1 by omega, List.take_succ_cons,
      List.foldlM_cons, step_plain h hp]
    show List.foldlM Reader.step ⟨off + 1, .idle, _⟩ _ = _
    rw [ih]
    rw [show pushAll (b[k] :: (b.data.toList.drop (k + 1)).take (plainEnd b (k + 1) - (k + 1))) held =
      pushAll ((b.data.toList.drop (k + 1)).take (plainEnd b (k + 1) - (k + 1))) (held.push (Char.ofNat b[k].toNat))
      from rfl]
    simp only [Except.ok.injEq, ReaderState.mk.injEq, and_true]
    omega
  | case2 k h hp => simp; rfl
  | case3 k h => simp; rfl

private theorem plain_held (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (k : USize) :
    pushAll ((b.data.toList.drop k.toNat).take (plainEnd b k.toNat - k.toNat)) "" = plainStrAt b n hn k := by
  rw [pushAll, Ascii.foldl_push (plain_ascii b k.toNat) "" (Ascii.valid (plain_ascii b k.toNat)), String.empty_append]
  apply String.toByteArray_inj.mp
  show _ = b.extract _ _
  rw [plainEndAt_eq, extract_list]

private theorem take_token (b : ByteArray) {k p : Nat} (hk : k < p) (hp : p < b.size) :
    (b.data.toList.drop k).take (p + 1 - k) =
      b[k] :: ((b.data.toList.drop (k + 1)).take (p - (k + 1)) ++ [b[p]]) := by
  rw [drop_cons (by omega), show p + 1 - k = (p - (k + 1) + 1) + 1 by omega, List.take_succ_cons, List.take_add_one,
    List.getElem?_drop, show k + 1 + (p - (k + 1)) = p by omega]
  simp [ByteArray.getElem_eq_getElem_data, hp]

private theorem scan_close (S : Scan.State) (key : Bool) (held : String) :
    Scan.step { S with mode := .string key held .none } '"' =
      Scan.closeString { S with mode := .string key held .none } key held := by
  simp [Scan.step, Scan.stepString]

private theorem fold_token (b : ByteArray) {k : Nat} (hk : k < b.size) (hb : b[k] = 0x22)
    (hp : plainEnd b (k + 1) < b.size) (hq : b[plainEnd b (k + 1)] = 0x22) (off : Nat) (st : Scan.State) (key : Bool)
    (hm : Scan.step st '"' = some { st with mode := .string key "" .none }) {st' : Scan.State}
    (hc : Scan.closeString { st with mode := .string key (pushAll ((b.data.toList.drop (k + 1)).take
      (plainEnd b (k + 1) - (k + 1))) "") .none } key (pushAll ((b.data.toList.drop (k + 1)).take
      (plainEnd b (k + 1) - (k + 1))) "") = some st') :
    ((b.data.toList.drop k).take (plainEnd b (k + 1) + 1 - k)).foldlM Reader.step ⟨off, .idle, st⟩ =
      .ok ⟨off + (plainEnd b (k + 1) + 1 - k), .idle, st'⟩ := by
  have hpe := (plainEnd_spec b (k + 1)).1
  rw [take_token b (by omega) hp, List.foldlM_cons, hb, step_char (utf8_ascii (by decide)),
    show Char.ofNat (0x22 : UInt8).toNat = '"' by decide, hm]
  show List.foldlM Reader.step ⟨off + 1, .idle, { st with mode := .string key "" .none }⟩ _ = _
  rw [List.foldlM_append, fold_plain b (k + 1) (off + 1) st key ""]
  show List.foldlM Reader.step _ [b[plainEnd b (k + 1)]] = _
  rw [List.foldlM_cons, hq, step_char (utf8_ascii (by decide)), show Char.ofNat (0x22 : UInt8).toNat = '"' by decide,
    scan_close, hc]
  simp only [List.foldlM_nil]
  show Except.ok _ = Except.ok _
  simp only [Except.ok.injEq, ReaderState.mk.injEq, and_true]
  omega

private theorem token_fold {b : ByteArray} {n : USize} {hn : n.toNat = b.size} {i : USize} {st : Scan.State}
    {key : Bool} {j : USize} {st' : Scan.State} (h : i < n) (hq : b.uget i (hn ▸ h) = 0x22)
    (hm : Scan.step st '"' = some { st with mode := .string key "" .none })
    (ht : token b n hn i st key = some (j, st')) (off : Nat) :
    i.toNat < j.toNat ∧ j.toNat ≤ b.size ∧
      ((b.data.toList.drop i.toNat).take (j.toNat - i.toNat)).foldlM Reader.step ⟨off, .idle, st⟩ =
        .ok ⟨off + (j.toNat - i.toNat), .idle, st'⟩ := by
  unfold token at ht
  split at ht
  · next hj =>
    split at ht
    · next hc =>
      obtain ⟨st'', hst, hjst⟩ := Option.map_eq_some_iff.mp ht
      cases hjst
      have hi1 := usize_succ h
      have hpe := plainEndAt_eq b n hn (i + 1)
      rw [hi1] at hpe
      have hjn : (plainEndAt b n hn (i + 1)).toNat < b.size := hn ▸ hj
      have hj1 := usize_succ hj
      have hspec := (plainEnd_spec b (i.toNat + 1)).1
      have hb : b[i.toNat]'(by have : i.toNat < n.toNat := h; omega) = 0x22 := hq
      have hbp : b[(plainEndAt b n hn (i + 1)).toNat] = 0x22 := beq_iff_eq.mp hc
      have hheld := plain_held b n hn (i + 1)
      rw [hi1] at hheld
      rw [← hheld] at hst
      refine ⟨by omega, by omega, ?_⟩
      rw [hj1]
      revert hjn hbp
      rw [hpe]
      intro hjn hbp
      exact fold_token b (by omega) hb hjn hbp off st key hm hst
    · simp at ht
  · simp at ht

private theorem open_key {st : Scan.State} (hm : st.mode = .key) :
    Scan.step st '"' = some { st with mode := .string true "" .none } := by
  obtain ⟨budget, frames, result, mode⟩ := st
  cases hm
  simp [Scan.step, Scan.stepKey, Scan.gap]

private theorem open_value {st : Scan.State} (hm : st.mode = .value) :
    Scan.step st '"' = some { st with mode := .string false "" .none } := by
  obtain ⟨budget, frames, result, mode⟩ := st
  cases hm
  simp [Scan.step, Scan.stepValue, Scan.startValue, Scan.gap]

private theorem tokenFor_fold {b : ByteArray} {n : USize} {hn : n.toNat = b.size} {i : USize} {st : Scan.State}
    {j : USize} {st' : Scan.State} (h : i < n) (hq : b.uget i (hn ▸ h) = 0x22)
    (ht : tokenFor b n hn i st = some (j, st')) (off : Nat) :
    i.toNat < j.toNat ∧ j.toNat ≤ b.size ∧
      ((b.data.toList.drop i.toNat).take (j.toNat - i.toNat)).foldlM Reader.step ⟨off, .idle, st⟩ =
        .ok ⟨off + (j.toNat - i.toNat), .idle, st'⟩ := by
  unfold tokenFor at ht
  split at ht
  · next hm => exact token_fold h hq (open_key hm) ht off
  · next hm => exact token_fold h hq (open_value hm) ht off
  · simp at ht

private theorem laneAt_sound (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) (off : Nat)
    (st : Scan.State) : Runs b i.toNat ⟨off, .idle, st⟩ (laneAt b n hn i off st) := by
  fun_induction laneAt b n hn i off st with
  | case1 i off st h hx j st' ht hj ih =>
    have hq : b.uget i (hn ▸ h) = 0x22 := by
      split at ht
      · next hq => exact beq_iff_eq.mp hq
      · simp at ht
    have ht' : tokenFor b n hn i st = some (j, st') := by simpa [hq] using ht
    obtain ⟨h1, h2, hf⟩ := tokenFor_fold h hq ht' off
    exact runs_trans (Nat.le_of_lt h1) h2 hf ih
  | case2 i off st h hx j st' ht hj => exact runs_stay b _ _
  | case3 i off st h hx ht st' hs hm =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx' : b[i.toNat].toNat < 0x80 := UInt8.lt_iff_toNat_lt.mp hx
    have hs' : Scan.step st (Char.ofNat b[i.toNat].toNat) = some st' := hs
    have hstep : Reader.step ⟨off, .idle, st⟩ b[i.toNat] = .ok ⟨off + 1, .idle, st'⟩ := by
      rw [step_char (utf8_ascii hx'), hs']
    exact runs_step hi hstep (runs_stay b _ _)
  | case4 i off st h hx ht st' hs hm ih =>
    have hi : i.toNat < b.size := hn ▸ h
    have hx' : b[i.toNat].toNat < 0x80 := UInt8.lt_iff_toNat_lt.mp hx
    have hs' : Scan.step st (Char.ofNat b[i.toNat].toNat) = some st' := hs
    have hstep : Reader.step ⟨off, .idle, st⟩ b[i.toNat] = .ok ⟨off + 1, .idle, st'⟩ := by
      rw [step_char (utf8_ascii hx'), hs']
    rw [usize_succ h] at ih
    exact runs_step hi hstep ih
  | case5 i off st h hx ht hs => exact runs_stay b _ _
  | case6 i off st h hx => exact runs_stay b _ _
  | case7 i off st h => exact runs_stay b _ _

private theorem toUSize_toNat {i : Nat} (h : i < USize.size) : i.toUSize.toNat = i := by
  rw [Nat.toUSize, USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt h]

private theorem laneRun_sound : Sound laneRun := by
  intro b i r
  obtain ⟨off, u, st⟩ := r
  cases u with
  | idle =>
    show Runs b i _ (if h : b.size < USize.size ∧ i ≤ b.size then _ else _)
    split
    · next h =>
      have := laneAt_sound b b.usize (by rw [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat', ← USize.size_eq_two_pow,
        Nat.mod_eq_of_lt h.1]) i.toUSize off st
      rwa [toUSize_toNat (by omega)] at this
    · exact runs_stay b i _
  | pending bs lo hi c => exact runs_stay b i _

private theorem dispatch_sound : Sound dispatch := by
  intro b i r
  obtain ⟨off, u, st⟩ := r
  cases u with
  | idle =>
    show Runs b i _ (if stringMode st then Reader.runString b i _ else laneRun b i _)
    split
    · exact runString_sound b i _
    · exact laneRun_sound b i _
  | pending bs lo hi c => exact runString_sound b i _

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

@[inline] def Value.reader (maxDepth : Nat) : ByteReader.{0} ReadError Value where
  State := Reader
  start := Reader.start maxDepth
  step := Reader.step
  feed := Reader.feed
  finish := Reader.finish
  feed_eq := Reader.feed_eq

end ExactJSON
