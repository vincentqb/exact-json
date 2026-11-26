module

@[expose] public section

namespace ExactJSON

namespace Utf8

def encode (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

inductive State where
  | idle
  | pending (bytes : List UInt8) (lo hi remaining : Nat)
  deriving DecidableEq, Repr

def State.bytes : State → List UInt8
  | .idle => []
  | .pending bytes _ _ _ => bytes

def State.Allows (st : State) (c : Char) : Prop := st.bytes <+: String.utf8EncodeChar c

def lead (n : Nat) : Option (Nat × Nat × Nat) :=
  if 0xC2 ≤ n ∧ n ≤ 0xDF then some ((n - 0xC0) * 64, (n - 0xC0) * 64 + 63, 1)
  else if 0xE0 ≤ n ∧ n ≤ 0xEF then
    some (max ((n - 0xE0) * 4096) 0x800, if n = 0xED then 0xD7FF else (n - 0xE0) * 4096 + 4095, 2)
  else if 0xF0 ≤ n ∧ n ≤ 0xF4 then
    some (max ((n - 0xF0) * 262144) 0x10000, min ((n - 0xF0) * 262144 + 262143) 0x10FFFF, 3)
  else none

def narrow (lo hi remaining n : Nat) : Nat × Nat :=
  let unit := 64 ^ (remaining - 1)
  let base := lo / (unit * 64) * (unit * 64) + (n - 0x80) * unit
  (max lo base, min hi (base + unit - 1))

def unitOf : Nat → Nat
  | 0 | 1 => 1
  | 2 => 64
  | 3 => 4096
  | r + 4 => 64 ^ (r + 3)

def narrowFast (lo hi remaining n : Nat) : Nat × Nat :=
  let unit := unitOf remaining
  let base := lo / (unit * 64) * (unit * 64) + (n - 0x80) * unit
  (max lo base, min hi (base + unit - 1))

@[csimp] theorem narrow_eq_narrowFast : @narrow = @narrowFast := by
  funext lo hi remaining n
  have h : unitOf remaining = 64 ^ (remaining - 1) := by
    match remaining with
    | 0 | 1 | 2 | 3 => rfl
    | r + 4 => rfl
  simp only [narrow, narrowFast, h]

@[inline] def step : State → UInt8 → Option (State × Option Char)
  | .idle, b =>
    if b.toNat < 0x80 then some (.idle, some (Char.ofNat b.toNat))
    else (lead b.toNat).map fun (lo, hi, r) => (.pending [b] lo hi r, none)
  | .pending bytes lo hi r, b =>
    if 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF then
      if (narrow lo hi r b.toNat).1 ≤ (narrow lo hi r b.toNat).2 then
        if r = 1 then some (.idle, some (Char.ofNat (narrow lo hi r b.toNat).1))
        else some (.pending (bytes ++ [b]) (narrow lo hi r b.toNat).1 (narrow lo hi r b.toNat).2 (r - 1), none)
      else none
    else none

def push : Option (List Char × State) → UInt8 → Option (List Char × State)
  | none, _ => none
  | some (cs, st), b => (step st b).map fun (st', c) => (cs ++ c.toList, st')

def decode (p : List UInt8) : Option (List Char × State) := p.foldl push (some ([], .idle))

end Utf8

end ExactJSON
