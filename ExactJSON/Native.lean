module

public import ExactJSON.Canonical

public section

namespace ExactJSON

namespace Native

def timeBound (n : Nat) : Nat := 40 * ((n + 1) * (Nat.log2 (n + 1) + 1) ^ 2) + 50000000

private structure Lexer where
  inString : Bool
  escaped : Bool
  keyCharge : Nat
  digits : Nat
  frames : List (Option Nat)
  expectKey : Bool
  total : Nat

private def logCost (n : Nat) : Nat := Nat.log2 (n + 1) + 1

private def Lexer.start : Lexer := ⟨false, false, 0, 0, [], false, 0⟩

private def numberByte (x : UInt8) : Bool := (48 ≤ x && x ≤ 57) || x == 43 || x == 45 || x == 46 || x == 69 || x == 101

private def framesAfter (frames : List (Option Nat)) (x : UInt8) : List (Option Nat) :=
  if x == 123 then some 0 :: frames
  else if x == 91 then none :: frames
  else if x == 125 || x == 93 then frames.drop 1
  else frames

private def keyAfter (frames : List (Option Nat)) (expectKey : Bool) (x : UInt8) : Bool :=
  if x == 123 then true
  else if x == 44 then (match frames with | some _ :: _ => true | _ => false)
  else if x == 34 || x == 58 || x == 91 || x == 125 || x == 93 then false
  else expectKey

private def Lexer.key (s : Lexer) (m : Nat) (rest : List (Option Nat)) (t : Nat) : Lexer :=
  { s with inString := true, keyCharge := logCost m, frames := some (m + 1) :: rest, expectKey := false
           total := t }

private def Lexer.open (s : Lexer) (t : Nat) : Lexer :=
  match s.frames, s.expectKey with
  | some m :: rest, true => s.key m rest t
  | _, _ => { s with inString := true, keyCharge := 0, expectKey := false, total := t }

private def Lexer.mark (s : Lexer) (x : UInt8) (t : Nat) : Lexer :=
  if x == 34 then s.open t
  else { s with frames := framesAfter s.frames x, expectKey := keyAfter s.frames s.expectKey x, total := t }

private def Lexer.inside (s : Lexer) (x : UInt8) : Lexer :=
  if s.escaped then { s with escaped := false, total := s.total + 1 + s.keyCharge }
  else if x == 92 then { s with escaped := true, total := s.total + 1 + s.keyCharge }
  else if x == 34 then { s with inString := false, keyCharge := 0, total := s.total + 1 + s.keyCharge }
  else { s with total := s.total + 1 + s.keyCharge }

private def Lexer.digit (s : Lexer) : Lexer :=
  { s with digits := s.digits + 1, total := s.total + 1 + logCost (s.digits + 1) ^ 2 }

private def Lexer.step (lines : Bool) (s : Lexer) (x : UInt8) : Lexer :=
  if lines && x == 10 then { Lexer.start with total := s.total + 1 }
  else if s.inString then s.inside x
  else if 48 ≤ x && x ≤ 57 then s.digit
  else (if numberByte x then s else { s with digits := 0 }).mark x (s.total + 1)

private def workWith (lines : Bool) (b : ByteArray) : Nat := (b.data.toList.foldl (Lexer.step lines) Lexer.start).total

def work (b : ByteArray) : Nat := workWith false b

def lineWork (b : ByteArray) : Nat := workWith true b

private theorem log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.log2_zero]
  · exact (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le (by omega)) h)

private theorem logCost_mono {a b : Nat} (h : a ≤ b) : logCost a ≤ logCost b := by
  unfold logCost
  have := log2_mono (show a + 1 ≤ b + 1 by omega)
  omega

private theorem one_le_logCost (n : Nat) : 1 ≤ logCost n := by
  unfold logCost
  omega

private def Bounded (k : Nat) (s : Lexer) : Prop :=
  s.digits ≤ k ∧ (∀ o ∈ s.frames, ∀ m ∈ o, m ≤ k) ∧ s.keyCharge ≤ logCost k

private theorem bounded_start (k : Nat) : Bounded k Lexer.start := by
  refine ⟨Nat.zero_le _, ?_, Nat.zero_le _⟩
  intro o ho
  simp [Lexer.start] at ho

private theorem bounded_mono {k k' : Nat} (h : k ≤ k') {s : Lexer} (hs : Bounded k s) : Bounded k' s :=
  ⟨Nat.le_trans hs.1 h, fun o ho m hm => Nat.le_trans (hs.2.1 o ho m hm) h,
    Nat.le_trans hs.2.2 (logCost_mono h)⟩

private theorem framesAfter_bounded {k : Nat} {frames : List (Option Nat)} (h : ∀ o ∈ frames, ∀ m ∈ o, m ≤ k)
    (x : UInt8) : ∀ o ∈ framesAfter frames x, ∀ m ∈ o, m ≤ k := by
  unfold framesAfter
  split
  · intro o ho m hm
    rcases List.mem_cons.1 ho with rfl | ho
    · simp at hm
      omega
    · exact h o ho m hm
  · split
    · intro o ho m hm
      rcases List.mem_cons.1 ho with rfl | ho
      · simp at hm
      · exact h o ho m hm
    · split
      · exact fun o ho m hm => h o (List.mem_of_mem_drop ho) m hm
      · exact h

private theorem open_bounded (k : Nat) (s : Lexer) (hs : Bounded k s) (t : Nat) :
    Bounded (k + 1) (s.open t) ∧ (s.open t).total = t := by
  have hs' := bounded_mono (Nat.le_succ k) hs
  unfold Lexer.open
  split
  · rename_i m rest hfr _
    have hm : m ≤ k := hs.2.1 (some m) (by rw [hfr]; exact List.mem_cons_self ..) m rfl
    refine ⟨⟨hs'.1, ?_, logCost_mono (by omega)⟩, rfl⟩
    intro o ho n hn
    rcases List.mem_cons.1 ho with rfl | ho
    · simp at hn
      omega
    · exact hs'.2.1 o (by rw [hfr]; exact List.mem_cons_of_mem _ ho) n hn
  · exact ⟨⟨hs'.1, hs'.2.1, Nat.zero_le _⟩, rfl⟩

private theorem mark_bounded (k : Nat) (s : Lexer) (hs : Bounded k s) (x : UInt8) (t : Nat) :
    Bounded (k + 1) (s.mark x t) ∧ (s.mark x t).total = t := by
  have hs' := bounded_mono (Nat.le_succ k) hs
  unfold Lexer.mark
  split
  · exact open_bounded k s hs t
  · exact ⟨⟨hs'.1, framesAfter_bounded hs'.2.1 x, hs'.2.2⟩, rfl⟩

private theorem inside_bounded (k : Nat) (s : Lexer) (hs : Bounded k s) (x : UInt8) :
    Bounded k (s.inside x) ∧ (s.inside x).total = s.total + 1 + s.keyCharge := by
  unfold Lexer.inside
  split
  · exact ⟨hs, rfl⟩
  · split
    · exact ⟨hs, rfl⟩
    · split
      · exact ⟨⟨hs.1, hs.2.1, Nat.zero_le _⟩, rfl⟩
      · exact ⟨hs, rfl⟩

private theorem step_bounded (lines : Bool) (k : Nat) (s : Lexer) (hs : Bounded k s) (x : UInt8) :
    Bounded (k + 1) (Lexer.step lines s x) ∧
      (Lexer.step lines s x).total ≤ s.total + (1 + logCost (k + 1) ^ 2) := by
  have hs' := bounded_mono (Nat.le_succ k) hs
  have hsq : logCost (k + 1) ≤ logCost (k + 1) ^ 2 := by
    have := one_le_logCost (k + 1)
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ this
  have hkc : s.keyCharge ≤ logCost (k + 1) := Nat.le_trans hs.2.2 (logCost_mono (Nat.le_succ k))
  unfold Lexer.step
  split
  · refine ⟨bounded_start _, ?_⟩
    show s.total + 1 ≤ _
    omega
  · split
    · obtain ⟨hb, ht⟩ := inside_bounded k s hs x
      exact ⟨bounded_mono (Nat.le_succ k) hb, by rw [ht]; omega⟩
    · split
      · refine ⟨⟨by show s.digits + 1 ≤ k + 1; have := hs.1; omega, hs'.2.1, hs'.2.2⟩, ?_⟩
        show s.total + 1 + logCost (s.digits + 1) ^ 2 ≤ _
        have h4 : logCost (s.digits + 1) ≤ logCost (k + 1) := logCost_mono (by have := hs.1; omega)
        have : logCost (s.digits + 1) ^ 2 ≤ logCost (k + 1) ^ 2 := Nat.pow_le_pow_left h4 2
        omega
      · have hn : Bounded k (if numberByte x then s else { s with digits := 0 }) := by
          split
          · exact hs
          · exact ⟨Nat.zero_le _, hs.2.1, hs.2.2⟩
        obtain ⟨hb, ht⟩ := mark_bounded k _ hn x (s.total + 1)
        exact ⟨hb, by rw [ht]; omega⟩

private theorem fold_bounded (lines : Bool) :
    ∀ (xs : List UInt8) (k : Nat) (s : Lexer), Bounded k s →
      (xs.foldl (Lexer.step lines) s).total ≤ s.total + xs.length * (1 + logCost (k + xs.length) ^ 2)
  | [], _, s, _ => by simp
  | x :: xs, k, s, hs => by
    obtain ⟨hb, ht⟩ := step_bounded lines k s hs x
    have ih := fold_bounded lines xs (k + 1) _ hb
    simp only [List.foldl_cons, List.length_cons]
    have hmono : logCost (k + 1) ^ 2 ≤ logCost (k + (xs.length + 1)) ^ 2 :=
      Nat.pow_le_pow_left (logCost_mono (by omega)) 2
    have heq : k + 1 + xs.length = k + (xs.length + 1) := by omega
    rw [heq] at ih
    have : (xs.length + 1) * (1 + logCost (k + (xs.length + 1)) ^ 2) =
        xs.length * (1 + logCost (k + (xs.length + 1)) ^ 2) + (1 + logCost (k + (xs.length + 1)) ^ 2) :=
      Nat.succ_mul _ _
    omega

private theorem workWith_le (lines : Bool) (b : ByteArray) :
    workWith lines b ≤ 2 * ((b.size + 1) * (Nat.log2 (b.size + 1) + 1) ^ 2) := by
  have h := fold_bounded lines b.data.toList 0 Lexer.start (bounded_start 0)
  have hlen : b.data.toList.length = b.size := Array.length_toList
  rw [hlen, Nat.zero_add] at h
  unfold workWith
  have hstart : Lexer.start.total = 0 := rfl
  rw [hstart, Nat.zero_add] at h
  have h2 : 1 ≤ logCost b.size ^ 2 := Nat.one_le_pow _ _ (one_le_logCost b.size)
  have h3 : b.size ≤ b.size * logCost b.size ^ 2 := Nat.le_mul_of_pos_right _ h2
  have h4 : b.size * (1 + logCost b.size ^ 2) = b.size + b.size * logCost b.size ^ 2 := by
    rw [Nat.mul_add, Nat.mul_one]
  have h5 : (b.size + 1) * logCost b.size ^ 2 = b.size * logCost b.size ^ 2 + logCost b.size ^ 2 := Nat.succ_mul _ _
  have h6 : logCost b.size = Nat.log2 (b.size + 1) + 1 := rfl
  rw [← h6]
  omega

theorem work_le (b : ByteArray) : work b ≤ 2 * ((b.size + 1) * (Nat.log2 (b.size + 1) + 1) ^ 2) :=
  workWith_le false b

theorem lineWork_le (b : ByteArray) : lineWork b ≤ 2 * ((b.size + 1) * (Nat.log2 (b.size + 1) + 1) ^ 2) :=
  workWith_le true b


def workBound (w : Nat) : Nat := 1700 * w + 10000

@[extern "exactjson_read_nanos"] opaque readNanos : @& Spelling → @& Nat → @& ByteArray → Nat

@[extern "exactjson_read_instructions"] opaque readInstructions : @& Spelling → @& Nat → @& ByteArray → Nat

@[extern "exactjson_render_instructions"] opaque renderInstructions : @& Value → Nat

@[extern "exactjson_stream_instructions"] opaque streamInstructions : @& Spelling → @& Nat → @& ByteArray → Nat

axiom read_time : ∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
  readNanos sp maxDepth b ≤ timeBound b.size

axiom read_instructions : ∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
  readInstructions sp maxDepth b ≤ workBound (work b)

axiom render_instructions : ∀ (v : Value), renderInstructions v ≤ workBound (work (write v).toUTF8)

axiom stream_instructions : ∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
  streamInstructions sp maxDepth b ≤ workBound (lineWork b)

private theorem workBound_mono {a b : Nat} (h : a ≤ b) : workBound a ≤ workBound b :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

theorem read_instructions_le (sp : Spelling) (maxDepth : Nat) (b : ByteArray) :
    readInstructions sp maxDepth b ≤ workBound (2 * ((b.size + 1) * (Nat.log2 (b.size + 1) + 1) ^ 2)) :=
  Nat.le_trans (read_instructions sp maxDepth b) (workBound_mono (work_le b))

theorem stream_instructions_le (sp : Spelling) (maxDepth : Nat) (b : ByteArray) :
    streamInstructions sp maxDepth b ≤ workBound (2 * ((b.size + 1) * (Nat.log2 (b.size + 1) + 1) ^ 2)) :=
  Nat.le_trans (stream_instructions sp maxDepth b) (workBound_mono (lineWork_le b))

end Native

end ExactJSON
