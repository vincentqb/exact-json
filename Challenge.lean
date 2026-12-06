module

public import ExactJSON.Value
public import ExactJSON.Rfc8259
public import ExactJSON.Canonical
public import ExactJSON.Calendar
public import ExactJSON.Shapes
public import ExactJSON.Native
meta import SoftwareChallenge

public section

namespace ExactJSON

universe u v w

def Value.render : Value → String := sorry

def Value.reader : Spelling → Nat → ByteReader.{0} ReadError Value := sorry

def Value.read : Spelling → Nat → ByteArray → Except ReadError Value := sorry

def Value.renderLines : Array Value → String := sorry

def Value.readLines : Spelling → Nat → ByteArray → Except String (Array Value) := sorry

def encode {α : Type u} [ToValue α] : α → String := sorry

def decode {α : Type u} [FromValue α] : Nat → ByteArray → Except String α := sorry

def encodeLines {α : Type u} [ToValue α] : Array α → String := sorry

def decodeLines {α : Type u} [FromValue α] : Nat → ByteArray → Except String (Array α) := sorry

def ByteReader.lines {ε : Type v} {β : Type w} : ByteReader.{u} ε β → LineReader.{u} ε β := sorry

def DateTime.parse? : String → Option DateTime := sorry

instance instToValueLocalDate : ToValue LocalDate := sorry

instance instFromValueLocalDate : FromValue LocalDate := sorry

instance instToValueLocalTime : ToValue LocalTime := sorry

instance instFromValueLocalTime : FromValue LocalTime := sorry

instance instToValueLocalDateTime : ToValue LocalDateTime := sorry

instance instFromValueLocalDateTime : FromValue LocalDateTime := sorry

instance instToValueOffsetDateTime : ToValue OffsetDateTime := sorry

instance instFromValueOffsetDateTime : FromValue OffsetDateTime := sorry

instance instToValueDateTime : ToValue DateTime := sorry

instance instFromValueDateTime : FromValue DateTime := sorry

instance Example.instToValuePoint : ToValue Example.Point := sorry

instance Example.instFromValuePoint : FromValue Example.Point := sorry

instance Example.instToValueShape : ToValue Example.Shape := sorry

instance Example.instFromValueShape : FromValue Example.Shape := sorry

instance Example.instToValueEnvelope : ToValue Example.Envelope := sorry

instance Example.instFromValueEnvelope : FromValue Example.Envelope := sorry

instance Example.instToValueOutline : ToValue Example.Outline := sorry

instance Example.instFromValueOutline : FromValue Example.Outline := sorry

instance Example.instToValueThread : ToValue Example.Thread := sorry

instance Example.instFromValueThread : FromValue Example.Thread := sorry

instance Example.instToValueEvent : ToValue Example.Event := sorry

instance Example.instFromValueEvent : FromValue Example.Event := sorry

instance Example.instToValueCall : ToValue Example.Call := sorry

instance Example.instFromValueCall : FromValue Example.Call := sorry

instance Example.instToValueRef : ToValue Example.Ref := sorry

instance Example.instFromValueRef : FromValue Example.Ref := sorry

instance Example.instToValueOutcome : ToValue Example.Outcome := sorry

instance Example.instFromValueOutcome : FromValue Example.Outcome := sorry

instance instToValueString : ToValue String := sorry

instance instFromValueString : FromValue String := sorry

instance instToValueBool : ToValue Bool := sorry

instance instFromValueBool : FromValue Bool := sorry

instance instToValueInt : ToValue Int := sorry

instance instFromValueInt : FromValue Int := sorry

instance instToValueNat : ToValue Nat := sorry

instance instFromValueNat : FromValue Nat := sorry

instance instToValueUInt8 : ToValue UInt8 := sorry

instance instFromValueUInt8 : FromValue UInt8 := sorry

instance instToValueUInt16 : ToValue UInt16 := sorry

instance instFromValueUInt16 : FromValue UInt16 := sorry

instance instToValueUInt32 : ToValue UInt32 := sorry

instance instFromValueUInt32 : FromValue UInt32 := sorry

instance instToValueUInt64 : ToValue UInt64 := sorry

instance instFromValueUInt64 : FromValue UInt64 := sorry

instance instToValueInt8 : ToValue Int8 := sorry

instance instFromValueInt8 : FromValue Int8 := sorry

instance instToValueInt16 : ToValue Int16 := sorry

instance instFromValueInt16 : FromValue Int16 := sorry

instance instToValueInt32 : ToValue Int32 := sorry

instance instFromValueInt32 : FromValue Int32 := sorry

instance instToValueInt64 : ToValue Int64 := sorry

instance instFromValueInt64 : FromValue Int64 := sorry

instance instToValueDecimal : ToValue Decimal := sorry

instance instFromValueDecimal : FromValue Decimal := sorry

instance instToValueChar : ToValue Char := sorry

instance instFromValueChar : FromValue Char := sorry

instance instToValueFiniteFloat : ToValue FiniteFloat := sorry

instance instFromValueFiniteFloat : FromValue FiniteFloat := sorry

instance instToValueArray {α : Type u} [ToValue α] : ToValue (Array α) := sorry

instance instFromValueArray {α : Type u} [FromValue α] : FromValue (Array α) := sorry

instance instToValueList {α : Type u} [ToValue α] : ToValue (List α) := sorry

instance instFromValueList {α : Type u} [FromValue α] : FromValue (List α) := sorry

instance instToValueProd {α β : Type u} [ToValue α] [ToValue β] : ToValue (α × β) := sorry

instance instFromValueProd {α β : Type u} [FromValue α] [FromValue β] : FromValue (α × β) := sorry

instance instToValueOptionOfNotNull {α : Type u} [ToValue α] [NotNull α] : ToValue (Option α) := sorry

instance instFromValueOptionOfNotNull {α : Type u} [ToValue α] [FromValue α] [NotNull α] : FromValue (Option α) := sorry

instance instToValueExtTreeMapString {α : Type u} [ToValue α] : ToValue (Std.ExtTreeMap String α) := sorry

instance instFromValueExtTreeMapString {α : Type u} [FromValue α] : FromValue (Std.ExtTreeMap String α) := sorry

theorem read_spelling (sp : Spelling) (maxDepth : Nat) (b : ByteArray) (v : Value) :
    Value.read sp maxDepth b = .ok v ↔ sp.Spells b v ∧ v.depth ≤ maxDepth := by
  sorry

theorem read_streams (sp : Spelling) (maxDepth : Nat) (b : ByteArray) :
    Value.read sp maxDepth b =
      b.foldlM (Value.reader sp maxDepth).step (Value.reader sp maxDepth).start >>= (Value.reader sp maxDepth).finish := by
  sorry

theorem read_begins (sp : Spelling) (maxDepth : Nat) (p : ByteArray) :
    (∃ r, p.foldlM (Value.reader sp maxDepth).step (Value.reader sp maxDepth).start = .ok r) ↔ sp.Begins maxDepth p := by
  sorry

theorem read_refuses (sp : Spelling) (maxDepth : Nat) (b : ByteArray) (e : ReadError)
    (h : Value.read sp maxDepth b = .error e) :
    e.offset ≤ b.size ∧ sp.Begins maxDepth (b.extract 0 e.offset) ∧
      (e.offset < b.size → ¬ sp.Begins maxDepth (b.extract 0 (e.offset + 1))) := by
  sorry

theorem read_render_sorted (v w : Value) : Rfc8259.Text v.render.toList w ↔ v.Distinct ∧ w = v.sorted := by
  sorry

theorem render_no_control (v : Value) : ∀ c ∈ v.render.toList, mustEscape c = false := by
  sorry

theorem encode_eq {α : Type u} [ToValue α] (a : α) : encode a = (toValue a).render := by
  sorry

theorem decode_eq {α : Type u} [FromValue α] (maxDepth : Nat) (b : ByteArray) (a : α) :
    decode maxDepth b = .ok a ↔ ∃ v, Value.read .canonical maxDepth b = .ok v ∧ fromValue? v = .ok a := by
  sorry

theorem render_composes (v : Value) : v.render = write v := by
  sorry

theorem codec_string : ExactCodec Value.string := by
  sorry

theorem codec_bool : ExactCodec Value.boolean := by
  sorry

theorem codec_int : ExactCodec Value.integer := by
  sorry

theorem codec_nat : ExactCodec (fun n : Nat => Value.integer n) := by
  sorry

theorem codec_uInt8 : ExactCodec (fun n : UInt8 => Value.integer n.toNat) := by
  sorry

theorem codec_uInt16 : ExactCodec (fun n : UInt16 => Value.integer n.toNat) := by
  sorry

theorem codec_uInt32 : ExactCodec (fun n : UInt32 => Value.integer n.toNat) := by
  sorry

theorem codec_uInt64 : ExactCodec (fun n : UInt64 => Value.integer n.toNat) := by
  sorry

theorem codec_int8 : ExactCodec (fun n : Int8 => Value.integer n.toInt) := by
  sorry

theorem codec_int16 : ExactCodec (fun n : Int16 => Value.integer n.toInt) := by
  sorry

theorem codec_int32 : ExactCodec (fun n : Int32 => Value.integer n.toInt) := by
  sorry

theorem codec_int64 : ExactCodec (fun n : Int64 => Value.integer n.toInt) := by
  sorry

theorem codec_decimal : ExactCodec Value.decimal := by
  sorry

theorem codec_char : ExactCodec (fun c : Char => Value.string (String.singleton c)) := by
  sorry

theorem codec_finiteFloat (x : FiniteFloat) :
    (∃ d : Decimal, toValue x = .decimal d ∧ d.IsShortest x.val) ∧ ∀ w : Value, fromValue? w = .ok x ↔ w = toValue x := by
  sorry

theorem codec_array {α : Type u} [ToValue α] [FromValue α] (xs : Array α) :
    toValue xs = .array (xs.map toValue) ∧
      ∀ w : Value, fromValue? w = .ok xs ↔ ∃ vs : Array Value, w = .array vs ∧ vs.toList.mapM fromValue? = .ok xs.toList := by
  sorry

theorem codec_list {α : Type u} [ToValue α] [FromValue α] (xs : List α) :
    toValue xs = .array (xs.map toValue).toArray ∧
      ∀ w : Value, fromValue? w = .ok xs ↔ ∃ vs : Array Value, w = .array vs ∧ vs.toList.mapM fromValue? = .ok xs := by
  sorry

theorem codec_prod {α β : Type u} [ToValue α] [ToValue β] [FromValue α] [FromValue β] (a : α) (b : β) :
    toValue (a, b) = .array #[toValue a, toValue b] ∧
      ∀ w : Value, fromValue? w = .ok (a, b) ↔
        ∃ va vb : Value, w = .array #[va, vb] ∧ fromValue? va = .ok a ∧ fromValue? vb = .ok b := by
  sorry

theorem codec_option {α : Type u} [ToValue α] [FromValue α] [NotNull α] (o : Option α) :
    toValue o = (match o with | none => .null | some a => toValue a) ∧
      ∀ w : Value, fromValue? w = .ok o ↔
        (match o with | none => w = .null | some a => w ≠ .null ∧ fromValue? w = .ok a) := by
  sorry

theorem codec_extTreeMap {α : Type u} [ToValue α] [FromValue α] (m : Std.ExtTreeMap String α) :
    toValue m = .table (m.toList.map fun (k, a) => (k, toValue a)).toArray ∧
      ∀ w : Value, fromValue? w = .ok m ↔
        ∃ ms : Array (String × Value), w = .table ms ∧ ms.toList.mapM (fun (k, v) => (k, ·) <$> fromValue? v) = .ok m.toList := by
  sorry

theorem renderLines_eq (vs : Array Value) :
    Value.renderLines vs = String.join (vs.toList.map fun v => v.render ++ "\n") := by
  sorry

theorem readLines_framing (sp : Spelling) (maxDepth : Nat) (b : ByteArray) (vs : Array Value) :
    Value.readLines sp maxDepth b = .ok vs ↔
      ∃ lines : List ByteArray, b.data.toList = (lines.map fun l => l.data.toList ++ [10]).flatten ∧
        (∀ l ∈ lines, 10 ∉ l.data.toList) ∧ lines.mapM (Value.read sp maxDepth) = .ok vs.toList := by
  sorry

theorem encodeLines_eq {α : Type u} [ToValue α] (as : Array α) :
    encodeLines as = Value.renderLines (as.map toValue) := by
  sorry

theorem decodeLines_eq {α : Type u} [FromValue α] (maxDepth : Nat) (b : ByteArray) (as : Array α) :
    decodeLines maxDepth b = .ok as ↔
      ∃ vs, Value.readLines .canonical maxDepth b = .ok vs ∧ vs.toList.mapM fromValue? = .ok as.toList := by
  sorry

theorem lines_stream {ε : Type v} {β : Type w} (r : ByteReader.{u} ε β) (lines : List (List UInt8)) (rest : List UInt8)
    (hlines : ∀ l ∈ lines, 10 ∉ l) (hrest : 10 ∉ rest) :
    (Lines.outputs r.lines.step r.lines.start ((lines.map (· ++ [10])).flatten ++ rest)).2 =
      lines.map fun l => (l.foldlM r.step r.start).bind r.finish := by
  sorry

theorem lines_finish {ε : Type v} {β : Type w} (r : ByteReader.{u} ε β) (lines : List (List UInt8)) (rest : List UInt8)
    (hlines : ∀ l ∈ lines, 10 ∉ l) (hrest : 10 ∉ rest) :
    r.lines.finish (Lines.outputs r.lines.step r.lines.start ((lines.map (· ++ [10])).flatten ++ rest)).1 =
      if rest = [] then none else some ((rest.foldlM r.step r.start).bind r.finish) := by
  sorry

theorem lines_reset {ε : Type v} {β : Type w} (r : ByteReader.{u} ε β) (p : List UInt8) :
    (Lines.outputs r.lines.step r.lines.start (p ++ [10])).1 = r.lines.start := by
  sorry

theorem dateTime_parse (s : String) (d : DateTime) : DateTime.parse? s = some d ↔ d.text = s := by
  sorry

theorem codec_localDate : ExactCodec (fun d : LocalDate => Value.string d.text) := by
  sorry

theorem codec_localTime : ExactCodec (fun t : LocalTime => Value.string t.text) := by
  sorry

theorem codec_localDateTime : ExactCodec (fun dt : LocalDateTime => Value.string dt.text) := by
  sorry

theorem codec_offsetDateTime : ExactCodec (fun dt : OffsetDateTime => Value.string dt.text) := by
  sorry

theorem codec_dateTime : ExactCodec (fun d : DateTime => Value.string d.text) := by
  sorry

theorem codec_point (p : Example.Point) :
    toValue p = .table ((match p.label? with | none => #[] | some l => #[("label", toValue l)]) ++
      #[("x", toValue p.x), ("y", toValue p.y)]) := by
  sorry

theorem codec_shape (s : Example.Shape) :
    toValue s = (match s with
      | .dot => .string "dot"
      | .circle r => .table #[("circle", .table #[("radius", toValue r)])]
      | .rect w h => .table #[("rect", .table #[("height", toValue h), ("width", toValue w)])]
      | .tagged n => .table #[("tagged", toValue n)]
      | .pair n t => .table #[("pair", .array #[toValue n, toValue t])]
      | .scaled f inner => .table #[("scaled", .table #[("factor", toValue f), ("inner", toValue inner)])]) := by
  sorry

theorem codec_envelope (e : Example.Envelope) :
    toValue e = .table (#[("id", toValue e.id)] ++
      (match e.note? with | none => #[] | some none => #[("note", .null)] | some (some n) => #[("note", toValue n)]) ++
      #[("shape", toValue e.shape)]) := by
  sorry

theorem codec_outline (o : Example.Outline) :
    toValue o = (match o with
      | .item t => .table #[("item", .table #[("title", toValue t)])]
      | .part t cs => .table #[("part", .table #[("children", toValue cs), ("title", toValue t)])]) := by
  sorry

theorem codec_thread (t : Example.Thread) :
    toValue t = .table ((match t.reply? with | none => #[] | some r => #[("reply", toValue r)]) ++
      #[("text", toValue t.text)]) := by
  sorry

theorem lawful_examples : LawfulValue Example.Point ∧ LawfulValue Example.Shape ∧ LawfulValue Example.Envelope ∧
    LawfulValue Example.Outline ∧ LawfulValue Example.Thread := by
  sorry

theorem view_point (w : Value) :
    FromValue.view (α := Example.Point) w = Value.keepWith [("label", id), ("x", id), ("y", id)] w := by
  sorry

theorem view_shape (w : Value) :
    FromValue.view (α := Example.Shape) w = Value.keepWith [("circle", Value.keepWith [("radius", id)]), ("dot", id),
      ("pair", id), ("rect", Value.keepWith [("height", id), ("width", id)]),
      ("scaled", Value.keepWith [("factor", id), ("inner", FromValue.view (α := Example.Shape))]), ("tagged", id)] w := by
  sorry

theorem view_envelope (w : Value) :
    FromValue.view (α := Example.Envelope) w =
      Value.keepWith [("id", id), ("note", id), ("shape", FromValue.view (α := Example.Shape))] w := by
  sorry

theorem view_outline (w : Value) :
    FromValue.view (α := Example.Outline) w = Value.keepWith [("item", Value.keepWith [("title", id)]),
      ("part", Value.keepWith [("children", FromValue.view (α := Array Example.Outline)), ("title", id)])] w := by
  sorry

theorem view_thread (w : Value) :
    FromValue.view (α := Example.Thread) w =
      Value.keepWith [("reply", FromValue.view (α := Example.Thread)), ("text", id)] w := by
  sorry

theorem codec_event (e : Example.Event) :
    toValue e = (match e with
      | .opened p => .table #[("kind", .string "opened"), ("path", toValue p)]
      | .closed p c => .table #[("code", toValue c), ("kind", .string "closed"), ("path", toValue p)]
      | .ping => .table #[("kind", .string "ping")]) := by
  sorry

theorem codec_call (c : Example.Call) :
    toValue c = (match c with
      | .move s t => .table #[("method", .string "move"), ("params", .table #[("source", toValue s), ("target", toValue t)])]
      | .echo s => .table #[("method", .string "echo"), ("params", toValue s)]
      | .exit => .table #[("method", .string "exit")]) := by
  sorry

theorem codec_ref (r : Example.Ref) :
    toValue r = (match r with
      | .name s => toValue s
      | .number n => toValue n) := by
  sorry

theorem codec_outcome (o : Example.Outcome) :
    toValue o = (match o with
      | .ok n => .table #[("result", toValue n)]
      | .fail e => .table #[("error", toValue e)]) := by
  sorry

theorem lawful_styles : LawfulValue Example.Event ∧ LawfulValue Example.Call ∧ LawfulValue Example.Ref ∧
    LawfulValue Example.Outcome := by
  sorry

theorem view_event (w : Value) :
    FromValue.view (α := Example.Event) w = Value.keepTagged "kind"
      [("closed", [("code", id), ("kind", id), ("path", id)]), ("opened", [("kind", id), ("path", id)]),
        ("ping", [("kind", id)])] w := by
  sorry

theorem view_call (w : Value) :
    FromValue.view (α := Example.Call) w = Value.keepAdjacent "method" "params"
      [("echo", id), ("exit", id), ("move", Value.keepWith [("source", id), ("target", id)])] w := by
  sorry

theorem view_ref (w : Value) :
    FromValue.view (α := Example.Ref) w = Value.keepUnique [(Value.kindIs .string, id), (Value.kindIs .integer, id)] w := by
  sorry

theorem view_outcome (w : Value) :
    FromValue.view (α := Example.Outcome) w = Value.keepUnique
      [(Value.hasKey "error", Value.keepWith [("error", id)]), (Value.hasKey "result", Value.keepWith [("result", id)])] w := by
  sorry

theorem read_spelling_rejects_null : kill read_spelling (Value.read := fun _ _ _ => .ok .null) := by
  sorry

theorem read_streams_rejects_constant :
    kill read_streams (Value.read := fun _ _ _ => .error ⟨0, ""⟩)
      (Value.reader := fun _ _ => ⟨Unit, (), fun r _ => .ok r, fun _ => .ok .null⟩) := by
  sorry

theorem read_begins_rejects_constant :
    kill read_begins (Value.reader := fun _ _ => ⟨Unit, (), fun r _ => .ok r, fun _ => .ok .null⟩) := by
  sorry

theorem read_refuses_rejects_start : kill read_refuses (Value.read := fun _ _ _ => .error ⟨0, ""⟩) := by
  sorry

theorem encode_eq_rejects_empty : kill encode_eq (encode := fun _ => "") := by
  sorry

theorem decode_eq_rejects_failure : kill decode_eq (decode := fun _ _ => .error "") := by
  sorry

theorem readLines_framing_rejects_empty : kill readLines_framing (Value.readLines := fun _ _ _ => .ok #[]) := by
  sorry

theorem decodeLines_eq_rejects_failure : kill decodeLines_eq (decodeLines := fun _ _ => .error "") := by
  sorry

theorem lines_stream_rejects_silent :
    kill lines_stream (ByteReader.lines := fun _ => ⟨PUnit, ⟨⟩, fun s _ => (s, none), fun _ => none⟩) := by
  sorry

theorem lines_stream_rejects_at_end :
    kill lines_stream (ByteReader.lines := fun r =>
      ⟨r.lines.State, r.lines.start, fun s x => ((r.lines.step s x).1, none), r.lines.finish⟩) := by
  sorry

theorem lines_stream_rejects_unrestarted :
    kill lines_stream (ByteReader.lines := fun r => ⟨r.State, r.start,
      fun s x => if x = 10 then (s, some (r.finish s)) else ((r.step s x).toOption.getD s, none), fun _ => none⟩) := by
  sorry

theorem lines_finish_rejects_none :
    kill lines_finish (ByteReader.lines := fun r => ⟨r.lines.State, r.lines.start, r.lines.step, fun _ => none⟩) := by
  sorry

theorem lines_reset_rejects_counting :
    kill lines_reset (ByteReader.lines := fun _ => ⟨ULift Nat, ⟨0⟩,
      fun n x => if x = 10 then (⟨n.down + 1⟩, none) else (n, none), fun _ => none⟩) := by
  sorry

theorem lines_reset_rejects_keeping_bytes :
    kill lines_reset (ByteReader.lines := fun _ => ⟨ULift (List UInt8), ⟨[]⟩, fun bs x => (⟨bs.down ++ [x]⟩, none),
      fun _ => none⟩) := by
  sorry

theorem lines_reset_rejects_unrestarted :
    kill lines_reset (ByteReader.lines := fun r => ⟨r.State, r.start,
      fun s x => if x = 10 then (s, some (r.finish s)) else ((r.step s x).toOption.getD s, none), fun _ => none⟩) := by
  sorry

theorem read_render_sorted_rejects_null : kill read_render_sorted (Value.render := fun _ => "null") := by
  sorry

theorem render_no_control_rejects_newline : kill render_no_control (Value.render := fun _ => "\n") := by
  sorry

theorem render_composes_rejects_null : kill render_composes (Value.render := fun _ => "null") := by
  sorry

theorem codec_string_rejects_null :
    kill codec_string (instToValueString := ⟨fun _ => .null⟩) (instFromValueString := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_bool_rejects_null :
    kill codec_bool (instToValueBool := ⟨fun _ => .null⟩) (instFromValueBool := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_int_rejects_null :
    kill codec_int (instToValueInt := ⟨fun _ => .null⟩) (instFromValueInt := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_nat_rejects_null :
    kill codec_nat (instToValueNat := ⟨fun _ => .null⟩) (instFromValueNat := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_uInt8_rejects_null :
    kill codec_uInt8 (instToValueUInt8 := ⟨fun _ => .null⟩) (instFromValueUInt8 := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_uInt16_rejects_null :
    kill codec_uInt16 (instToValueUInt16 := ⟨fun _ => .null⟩) (instFromValueUInt16 := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_uInt32_rejects_null :
    kill codec_uInt32 (instToValueUInt32 := ⟨fun _ => .null⟩) (instFromValueUInt32 := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_uInt64_rejects_null :
    kill codec_uInt64 (instToValueUInt64 := ⟨fun _ => .null⟩) (instFromValueUInt64 := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_int8_rejects_null :
    kill codec_int8 (instToValueInt8 := ⟨fun _ => .null⟩) (instFromValueInt8 := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_int16_rejects_null :
    kill codec_int16 (instToValueInt16 := ⟨fun _ => .null⟩) (instFromValueInt16 := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_int32_rejects_null :
    kill codec_int32 (instToValueInt32 := ⟨fun _ => .null⟩) (instFromValueInt32 := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_int64_rejects_null :
    kill codec_int64 (instToValueInt64 := ⟨fun _ => .null⟩) (instFromValueInt64 := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_decimal_rejects_null :
    kill codec_decimal (instToValueDecimal := ⟨fun _ => .null⟩) (instFromValueDecimal := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_char_rejects_null :
    kill codec_char (instToValueChar := ⟨fun _ => .null⟩) (instFromValueChar := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_finiteFloat_rejects_null :
    kill codec_finiteFloat (instToValueFiniteFloat := ⟨fun _ => .null⟩) (instFromValueFiniteFloat := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_array_rejects_null :
    kill codec_array (instToValueArray := ⟨fun _ => .null⟩) (instFromValueArray := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_list_rejects_null :
    kill codec_list (instToValueList := ⟨fun _ => .null⟩) (instFromValueList := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_prod_rejects_null :
    kill codec_prod (instToValueProd := ⟨fun _ => .null⟩) (instFromValueProd := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_option_rejects_constant :
    kill codec_option (instToValueOptionOfNotNull := ⟨fun _ => .null⟩)
      (instFromValueOptionOfNotNull := ⟨fun _ => .ok none, id⟩) := by
  sorry

theorem codec_extTreeMap_rejects_null :
    kill codec_extTreeMap (instToValueExtTreeMapString := ⟨fun _ => .null⟩)
      (instFromValueExtTreeMapString := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem renderLines_eq_rejects_empty : kill renderLines_eq (Value.renderLines := fun _ => "") := by
  sorry

theorem encodeLines_eq_rejects_constant :
    kill encodeLines_eq (encodeLines := fun _ => "x") (Value.renderLines := fun _ => "") := by
  sorry

theorem dateTime_parse_rejects_none : kill dateTime_parse (DateTime.parse? := fun _ => none) := by
  sorry

theorem codec_localDate_rejects_null :
    kill codec_localDate (instToValueLocalDate := ⟨fun _ => .null⟩) (instFromValueLocalDate := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_localTime_rejects_null :
    kill codec_localTime (instToValueLocalTime := ⟨fun _ => .null⟩) (instFromValueLocalTime := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_localDateTime_rejects_null :
    kill codec_localDateTime (instToValueLocalDateTime := ⟨fun _ => .null⟩) (instFromValueLocalDateTime := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_offsetDateTime_rejects_null :
    kill codec_offsetDateTime (instToValueOffsetDateTime := ⟨fun _ => .null⟩) (instFromValueOffsetDateTime := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_dateTime_rejects_null :
    kill codec_dateTime (instToValueDateTime := ⟨fun _ => .null⟩) (instFromValueDateTime := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem codec_point_rejects_null : kill codec_point (Example.instToValuePoint := ⟨fun _ => .null⟩) := by
  sorry

theorem codec_shape_rejects_null : kill codec_shape (Example.instToValueShape := ⟨fun _ => .null⟩) := by
  sorry

theorem codec_envelope_rejects_null : kill codec_envelope (Example.instToValueEnvelope := ⟨fun _ => .null⟩) := by
  sorry

theorem codec_outline_rejects_null : kill codec_outline (Example.instToValueOutline := ⟨fun _ => .null⟩) := by
  sorry

theorem codec_thread_rejects_null : kill codec_thread (Example.instToValueThread := ⟨fun _ => .null⟩) := by
  sorry

theorem lawful_examples_rejects_failure :
    kill lawful_examples (Example.instFromValuePoint := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem view_point_rejects_strict : kill view_point (Example.instFromValuePoint := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem view_point_rejects_dropped :
    kill view_point (Example.instFromValuePoint := ⟨fun _ => .error "", Value.keepWith [("x", id), ("y", id)]⟩) := by
  sorry

theorem view_shape_rejects_strict : kill view_shape (Example.instFromValueShape := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem view_shape_rejects_dropped :
    kill view_shape (Example.instFromValueShape := ⟨fun _ => .error "", Value.keepWith [("circle", id)]⟩) := by
  sorry

theorem view_envelope_rejects_strict :
    kill view_envelope (Example.instFromValueEnvelope := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem view_envelope_rejects_dropped :
    kill view_envelope (Example.instFromValueEnvelope :=
      ⟨fun _ => .error "", Value.keepWith [("id", id), ("shape", FromValue.view (α := Example.Shape))]⟩) := by
  sorry

theorem view_outline_rejects_strict :
    kill view_outline (Example.instFromValueOutline := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem view_outline_rejects_dropped :
    kill view_outline (Example.instFromValueOutline := ⟨fun _ => .error "", Value.keepWith [("item", id)]⟩) := by
  sorry

theorem view_thread_rejects_strict : kill view_thread (Example.instFromValueThread := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem view_thread_rejects_dropped :
    kill view_thread (Example.instFromValueThread := ⟨fun _ => .error "", Value.keepWith [("text", id)]⟩) := by
  sorry

theorem codec_event_rejects_null : kill codec_event (Example.instToValueEvent := ⟨fun _ => .null⟩) := by
  sorry

theorem codec_call_rejects_null : kill codec_call (Example.instToValueCall := ⟨fun _ => .null⟩) := by
  sorry

theorem codec_ref_rejects_null : kill codec_ref (Example.instToValueRef := ⟨fun _ => .null⟩) := by
  sorry

theorem codec_outcome_rejects_null : kill codec_outcome (Example.instToValueOutcome := ⟨fun _ => .null⟩) := by
  sorry

theorem lawful_styles_rejects_failure :
    kill lawful_styles (Example.instFromValueEvent := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem view_event_rejects_strict : kill view_event (Example.instFromValueEvent := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem view_event_rejects_dropped :
    kill view_event (Example.instFromValueEvent := ⟨fun _ => .error "", Value.keepTagged "kind"
      [("closed", [("code", id), ("kind", id)]), ("opened", [("kind", id), ("path", id)]), ("ping", [("kind", id)])]⟩) := by
  sorry

theorem view_call_rejects_strict : kill view_call (Example.instFromValueCall := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem view_call_rejects_dropped :
    kill view_call (Example.instFromValueCall := ⟨fun _ => .error "", Value.keepAdjacent "method" "params"
      [("echo", id), ("exit", id), ("move", Value.keepWith [("source", id)])]⟩) := by
  sorry

theorem view_ref_rejects_emptied : kill view_ref (Example.instFromValueRef := ⟨fun _ => .error "", Value.keepWith []⟩) := by
  sorry

theorem view_outcome_rejects_strict :
    kill view_outcome (Example.instFromValueOutcome := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem view_outcome_rejects_dropped :
    kill view_outcome (Example.instFromValueOutcome := ⟨fun _ => .error "", Value.keepUnique
      [(Value.hasKey "error", Value.keepWith [("error", id)]), (Value.hasKey "result", Value.keepWith [])]⟩) := by
  sorry

theorem view_outcome_rejects_first :
    kill view_outcome (Example.instFromValueOutcome := ⟨fun _ => .error "", fun w =>
      match [(Value.hasKey "error", Value.keepWith [("error", id)]),
        (Value.hasKey "result", Value.keepWith [("result", id)])].find? (·.1 w) with
      | some (_, f) => f w
      | none => w⟩) := by
  sorry

theorem world_consistent :
    ∃ (readNanos : Spelling → Nat → ByteArray → Nat) (readInstructions : Spelling → Nat → ByteArray → Nat)
      (renderInstructions : Value → Nat) (streamInstructions : Spelling → Nat → ByteArray → Nat),
      (∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray), readNanos sp maxDepth b ≤ Native.timeBound b.size) ∧
      (∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
        readInstructions sp maxDepth b ≤ Native.workBound (Native.work b)) ∧
      (∀ (v : Value), renderInstructions v ≤ Native.workBound (Native.work (write v).toUTF8)) ∧
      (∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
        streamInstructions sp maxDepth b ≤ Native.workBound (Native.lineWork b)) := by
  sorry

theorem read_refuses_applies : witness read_refuses := by
  sorry

theorem render_no_control_applies : witness render_no_control := by
  sorry

end ExactJSON
