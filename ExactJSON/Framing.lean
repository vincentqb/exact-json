module

public import ExactJSON.Read

@[expose] public section

namespace ExactJSON

inductive LinesState (σ : Type) where
  | reading (start current : σ) (pending : Bool)
  | failed (start before : σ) (byte : UInt8)

abbrev Lines (σ : Type) : Type := LinesState σ

def Lines.start {σ : Type} (s : σ) : Lines σ := .reading s s false

@[inline] def Lines.step {σ ε β : Type} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) :
    Lines σ → UInt8 → Lines σ × Option (Except ε β)
  | .reading s₀ s _, x =>
    if x = 10 then (.reading s₀ s₀ false, some (finish s))
    else
      match step s x with
      | .ok s' => (.reading s₀ s' true, none)
      | .error _ => (.failed s₀ s x, none)
  | .failed s₀ b y, x => if x = 10 then (.reading s₀ s₀ false, some (step b y >>= finish)) else (.failed s₀ b y, none)

def Lines.finish {σ ε β : Type} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) :
    Lines σ → Option (Except ε β)
  | .reading _ s p => if p then some (finish s) else none
  | .failed _ b y => some (step b y >>= finish)

def Lines.feed {σ ε β : Type} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (l : Lines σ)
    (b : ByteArray) : Lines σ × Array (Except ε β) :=
  b.foldl (fun acc x =>
    let r := Lines.step step finish acc.1 x
    (r.1, r.2.elim acc.2 acc.2.push)) (l, #[])

def Value.readStream (sp : Spelling) (maxDepth : Nat) : Lines Reader := Lines.start (Reader.start sp maxDepth)

def Reader.stepText (r : Reader) (x : UInt8) : Except String Reader := (Reader.step r x).mapError ReadError.text

def Reader.decode {α : Type} [FromValue α] (r : Reader) : Except String α :=
  (Reader.finish r).mapError ReadError.text >>= fromValue?

end ExactJSON
