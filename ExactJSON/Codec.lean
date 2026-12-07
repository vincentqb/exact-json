module

public import ExactJSON.Framing
public import ExactJSON.PartLaws
public import ExactJSON.Equality
public import ExactJSON.Float
public import Std.Data.ExtTreeMap

@[expose] public section

namespace ExactJSON

universe u

namespace Value

def typeName : Value → String
  | .null => "null"
  | .string _ => "string"
  | .integer _ => "integer"
  | .decimal _ => "decimal"
  | .boolean _ => "boolean"
  | .array _ => "array"
  | .table _ => "table"

end Value

def withContext {α : Type u} (context : String) (x : Except String α) : Except String α :=
  x.mapError fun e => s!"{context}: {e}"

def typeMismatch {α : Type u} (what : String) (v : Value) : Except String α :=
  .error (match v with
    | .null => s!"expected {what}, found null"
    | _ => s!"expected {what}, found {v.typeName} {v.render}")

instance : ToValue String := ⟨.string⟩
instance : FromValue String := ⟨fun | .string s => pure s | v => typeMismatch "a string" v, id⟩

instance : ToValue Bool := ⟨.boolean⟩
instance : FromValue Bool := ⟨fun | .boolean b => pure b | v => typeMismatch "a boolean" v, id⟩

instance : ToValue Int := ⟨.integer⟩
instance : FromValue Int := ⟨fun | .integer n => pure n | v => typeMismatch "an integer" v, id⟩

instance : ToValue Nat := ⟨fun n => .integer n⟩
instance : FromValue Nat where
  fromValue?
    | .integer n => if 0 ≤ n then pure n.toNat else typeMismatch "a natural number" (.integer n)
    | v => typeMismatch "a natural number" v

def Value.intInRange (lo hi : Int) (name : String) : Value → Except String Int
  | .integer n => if lo ≤ n && n ≤ hi then pure n else typeMismatch s!"an integer in {name}'s range" (.integer n)
  | v => typeMismatch s!"an integer ({name})" v

instance : ToValue UInt8 := ⟨fun n => .integer n.toNat⟩
instance : FromValue UInt8 := ⟨fun v => (Value.intInRange 0 (2 ^ 8 - 1) "UInt8" v).map (·.toNat.toUInt8), id⟩
instance : ToValue UInt16 := ⟨fun n => .integer n.toNat⟩
instance : FromValue UInt16 := ⟨fun v => (Value.intInRange 0 (2 ^ 16 - 1) "UInt16" v).map (·.toNat.toUInt16), id⟩
instance : ToValue UInt32 := ⟨fun n => .integer n.toNat⟩
instance : FromValue UInt32 := ⟨fun v => (Value.intInRange 0 (2 ^ 32 - 1) "UInt32" v).map (·.toNat.toUInt32), id⟩
instance : ToValue UInt64 := ⟨fun n => .integer n.toNat⟩
instance : FromValue UInt64 := ⟨fun v => (Value.intInRange 0 (2 ^ 64 - 1) "UInt64" v).map (·.toNat.toUInt64), id⟩
instance : ToValue Int8 := ⟨fun n => .integer n.toInt⟩
instance : FromValue Int8 := ⟨fun v => (Value.intInRange (-2 ^ 7) (2 ^ 7 - 1) "Int8" v).map Int8.ofInt, id⟩
instance : ToValue Int16 := ⟨fun n => .integer n.toInt⟩
instance : FromValue Int16 := ⟨fun v => (Value.intInRange (-2 ^ 15) (2 ^ 15 - 1) "Int16" v).map Int16.ofInt, id⟩
instance : ToValue Int32 := ⟨fun n => .integer n.toInt⟩
instance : FromValue Int32 := ⟨fun v => (Value.intInRange (-2 ^ 31) (2 ^ 31 - 1) "Int32" v).map Int32.ofInt, id⟩
instance : ToValue Int64 := ⟨fun n => .integer n.toInt⟩
instance : FromValue Int64 := ⟨fun v => (Value.intInRange (-2 ^ 63) (2 ^ 63 - 1) "Int64" v).map Int64.ofInt, id⟩

instance : Inhabited FiniteFloat := ⟨⟨0.0, by decide +kernel⟩⟩
instance : Repr FiniteFloat := ⟨fun x p => reprPrec x.val p⟩

instance : ToValue FiniteFloat := ⟨fun x => .decimal ((FloatText.shortest x.val).getD default)⟩
instance : FromValue FiniteFloat where
  fromValue?
    | .decimal d =>
      match floatOfFast? d.negative d.digits d.exponent with
      | some x =>
        if h : x.isFinite = true then
          match FloatText.shortest x with
          | some e =>
            if e = d then pure ⟨x, h⟩
            else .error s!"expected the shortest decimal of a float: write {decimalText e}, not {decimalText d}"
          | none => .error s!"expected a float, found {decimalText d}"
        else .error s!"a float beyond the range of binary64: {decimalText d}"
      | none => .error s!"a float beyond the range of binary64: {decimalText d}"
    | v => typeMismatch "a float" v

instance : ToValue Decimal := ⟨.decimal⟩
instance : FromValue Decimal := ⟨fun | .decimal d => pure d | v => typeMismatch "a decimal" v, id⟩

instance : ToValue Char := ⟨fun c => .string (String.singleton c)⟩
instance : FromValue Char where
  fromValue?
    | .string s => match s.toList with
      | [c] => pure c
      | _ => typeMismatch "a one-character string" (.string s)
    | v => typeMismatch "a one-character string" v

instance {α : Type u} [ToValue α] : ToValue (Array α) := ⟨fun xs => .array (xs.map toValue)⟩
instance {α : Type u} [FromValue α] : FromValue (Array α) where
  fromValue?
    | .array items => items.mapIdxM fun i v => withContext s!"[{i}]" (fromValue? v)
    | v => typeMismatch "an array" v
  view
    | .array items => .array (items.map (FromValue.view (α := α)))
    | v => v

instance {α : Type u} [ToValue α] : ToValue (List α) := ⟨fun xs => toValue xs.toArray⟩
instance {α : Type u} [FromValue α] : FromValue (List α) :=
  ⟨fun v => Array.toList <$> (fromValue? v : Except String (Array α)), FromValue.view (α := Array α)⟩

instance {α : Type u} {β : Type u} [ToValue α] [ToValue β] : ToValue (α × β) :=
  ⟨fun (a, b) => .array #[toValue a, toValue b]⟩
instance {α : Type u} {β : Type u} [FromValue α] [FromValue β] : FromValue (α × β) where
  fromValue?
    | .array #[a, b] => return (← withContext "[0]" (fromValue? a), ← withContext "[1]" (fromValue? b))
    | v => typeMismatch "an array of two items" v
  view
    | .array #[a, b] => .array #[FromValue.view (α := α) a, FromValue.view (α := β) b]
    | v => v

instance {α : Type u} [ToValue α] [NotNull α] : ToValue (Option α) :=
  ⟨fun | none => .null | some a => toValue a⟩
instance {α : Type u} [ToValue α] [FromValue α] [NotNull α] : FromValue (Option α) where
  fromValue?
    | .null => pure none
    | v => some <$> fromValue? v
  view := FromValue.view (α := α)

instance {α : Type u} [ToValue α] : ToValue (Std.ExtTreeMap String α) :=
  ⟨fun m => .table (m.toList.map fun (k, v) => (k, toValue v)).toArray⟩
instance {α : Type u} [FromValue α] : FromValue (Std.ExtTreeMap String α) where
  fromValue?
    | .table members =>
      if keysIncrease (members.toList.map (·.1)) then
        (Std.ExtTreeMap.ofList · compare) <$> members.toList.mapM fun (k, v) => (k, ·) <$> withContext k (fromValue? v)
      else typeMismatch "a table whose keys increase" (.table members)
    | v => typeMismatch "a table" v
  view
    | .table members => .table (members.map fun (k, v) => (k, FromValue.view (α := α) v))
    | v => v

instance : NotNull String := ⟨fun _ h => nomatch h⟩
instance : NotNull Bool := ⟨fun _ h => nomatch h⟩
instance : NotNull Int := ⟨fun _ h => nomatch h⟩
instance : NotNull Nat := ⟨fun _ h => nomatch h⟩
instance : NotNull UInt8 := ⟨fun _ h => nomatch h⟩
instance : NotNull UInt16 := ⟨fun _ h => nomatch h⟩
instance : NotNull UInt32 := ⟨fun _ h => nomatch h⟩
instance : NotNull UInt64 := ⟨fun _ h => nomatch h⟩
instance : NotNull Int8 := ⟨fun _ h => nomatch h⟩
instance : NotNull Int16 := ⟨fun _ h => nomatch h⟩
instance : NotNull Int32 := ⟨fun _ h => nomatch h⟩
instance : NotNull Int64 := ⟨fun _ h => nomatch h⟩
instance : NotNull Char := ⟨fun _ h => nomatch h⟩
instance : NotNull Decimal := ⟨fun _ h => nomatch h⟩
instance : NotNull FiniteFloat := ⟨fun _ h => nomatch h⟩
instance {α : Type u} [ToValue α] : NotNull (Array α) := ⟨fun _ h => nomatch h⟩
instance {α : Type u} [ToValue α] : NotNull (List α) := ⟨fun _ h => nomatch h⟩
instance {α β : Type u} [ToValue α] [ToValue β] : NotNull (α × β) := ⟨fun _ h => nomatch h⟩
instance {α : Type u} [ToValue α] : NotNull (Std.ExtTreeMap String α) := ⟨fun _ h => nomatch h⟩

theorem ExactCodec.of {α : Type u} [ToValue α] [FromValue α] {f : α → Value}
    (h : ∀ a, toValue a = f a ∧ ∀ w : Value, fromValue? w = .ok a ↔ w = f a)
    (hv : ∀ w : Value, FromValue.view (α := α) w = w := by intro; rfl) : ExactCodec f :=
  fun a => ⟨(h a).1, (h a).2, hv⟩

def encode {α : Type u} [ToValue α] (a : α) : String := (toValue a).render

def decodeRead {α : Type u} [FromValue α] : Except ReadError Value → Except DecodeError α
  | .error e => .error (.read e)
  | .ok v => (fromValue? v).mapError .value

def decode {α : Type u} [FromValue α] (maxDepth : Nat) (b : ByteArray) : Except DecodeError α :=
  decodeRead (Value.read .canonical maxDepth b)

def DecodeError.text : DecodeError → String
  | .read e => e.text
  | .value message => message

private theorem foldlM_mapError {σ : Type} {ε ε' : Type} (step : σ → UInt8 → Except ε σ) (g : ε → ε') :
    ∀ (l : List UInt8) (s : σ), l.foldlM (fun r x => (step r x).mapError g) s = (l.foldlM step s).mapError g
  | [], _ => rfl
  | x :: l, s => by
    simp only [List.foldlM_cons]
    cases step s x with
    | error e => rfl
    | ok s' => exact foldlM_mapError step g l s'

def decoder {α : Type u} [FromValue α] (maxDepth : Nat) : ByteReader.{0} DecodeError α where
  State := Reader
  start := Reader.start .canonical maxDepth
  step r x := (Reader.step r x).mapError .read
  feed r b := (Reader.feed r b).mapError .read
  finish r := decodeRead (Reader.finish r)
  feed_eq r b := by
    rw [Reader.feed_eq, byteArray_foldlM, byteArray_foldlM, foldlM_mapError]

def encodeLines {α : Type u} [ToValue α] (as : Array α) : String :=
  as.foldl (fun out a => (Value.renderTo out (toValue a)).push '\n') ""

def decodeLines {α : Type u} [FromValue α] (maxDepth : Nat) (b : ByteArray) :
    Except (LinesError DecodeError) (Array α) :=
  (decoder maxDepth).eachLine b

private theorem keysIncreaseFrom_iff (k : String) (l : List String) :
    keysIncreaseFrom k l = true ↔ (k :: l).Pairwise (· < ·) := by
  induction l generalizing k with
  | nil => simp [keysIncreaseFrom]
  | cons x rest ih =>
    simp only [keysIncreaseFrom, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hx, hp⟩
      refine List.Pairwise.cons ?_ hp
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact Std.lt_trans hx (List.rel_of_pairwise_cons hp hy)
    · intro h
      exact ⟨List.rel_of_pairwise_cons h (List.mem_cons_self ..), h.of_cons⟩

theorem keysIncrease_iff (l : List String) : keysIncrease l = true ↔ l.Pairwise (· < ·) := by
  cases l with
  | nil => simp [keysIncrease]
  | cons k rest => exact keysIncreaseFrom_iff k rest

theorem LawfulValue.fromValue_toValue {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] (a : α) :
    fromValue? (toValue a) = .ok a :=
  (LawfulValue.fromValue_iff a _).mpr (LawfulValue.view_toValue a)

theorem LawfulValue.fromValue_exact {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] (a : α) (w : Value)
    (h : fromValue? w = .ok a) : FromValue.view (α := α) w = toValue a :=
  (LawfulValue.fromValue_iff a w).mp h

theorem LawfulValue.read_greatest {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] {a : α} {w : Value}
    (h : fromValue? w = .ok a) : ∀ b : α, (toValue b).Part w → (toValue b).Part (toValue a) := fun b hb =>
  (LawfulValue.fromValue_iff a w).mp h ▸ LawfulValue.view_max b w hb

theorem nodup_of_increase {l : List String} (h : keysIncrease l = true) : l.Nodup :=
  List.Pairwise.imp (R := (· < ·)) (fun {a b} (hab : a < b) (heq : a = b) => by subst heq; exact Std.lt_irrefl hab) ((keysIncrease_iff l).mp h)

end ExactJSON
