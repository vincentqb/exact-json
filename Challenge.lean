module

public import ExactJSON.Value
public import ExactJSON.Rfc8259
public import ExactJSON.Canonical
public import ExactJSON.Calendar
public import ExactJSON.Shapes
public import ExactJSON.Native
meta import SoftwareChallenge

public section

/-!
# Canonical, strictly typed JSON

A JSON text (`Rfc8259.Text`) is a text of RFC 8259's grammar (`Rfc8259.Plain`, its strings as UTF-16
code units and its objects as lists of members) whose tree has a faithful value (`Rfc8259.Faithful`:
no string holds an unpaired surrogate, and no object repeats a key), the value it holds: each table
with its members in key order, and a number with a point or an exponent as the exact decimal it
spells, a `Decimal`, in normal form by construction (`Decimal.Normal`). A canonical text is a JSON
text that writing what it holds gives back. A value's text is `write` of its parts: in strings,
escapes for `"`, `\` and the characters `mustEscape` names, those JSON requires escaped (below
U+0020) and the rest of Unicode's categories Cc, Zl and Zp (U+007F to U+009F, U+2028, U+2029), and
no others, so that a text is one line of printable text; an integer in decimal, a decimal laid out
by `Decimal.text`, keys as they come. That text is JSON exactly when no table in the value repeats
a key (`Value.Distinct`), and holds the value with every table's members sorted by key
(`Value.sorted`); no text holds a character that `mustEscape` names. Reading takes bytes in a
spelling (`Spelling.Spells`):
`.canonical` takes exactly the UTF-8 encodings of canonical texts, and `.any` those of JSON texts,
each as the value it holds; either takes only values no deeper than a given bound, and reads a byte
at a time (`Reader`), so a text can arrive in pieces; in either spelling, reading fails at the first
byte that no text of the spelling within the bound goes on with (`Spelling.Begins`), and its error's
offset is the length of the longest prefix of the bytes that begins one. Reading n bytes natively
takes at most `Native.timeBound n` nanoseconds, about 40·n·log²n (`Native.read_time`, a world claim
the tests measure). Reading bytes, writing a text and reading a stream each take at most
`Native.workBound w` user-space instructions, where w is the work of their bytes (`Native.work`, and
`Native.lineWork` for a stream, which starts over at each line feed): one per byte, the logarithm of
its table's size per byte of a key, and the square of the logarithm of its number's length per digit,
at most 2·(n+1)·(log₂(n+1)+1)² for n bytes (`Native.work_le`) (`Native.read_instructions`,
`Native.render_instructions`, `Native.stream_instructions`, world claims the tests count). JSON Lines is texts each ended by a line feed, read line by line in either
spelling. Any reader that reads a text a byte at a time also reads a stream of lines as they arrive
(`Lines`): one result per line feed, that reader's result on the line before it, so a failed line
does not end the stream, and at the end the result on the bytes after the last line feed, if any;
after each line feed it is back where it started (`lines_reset`), so its memory does not grow with
the lines it has read.
A type's reader sees a part of a value (`Value.Part`: the value with some of its tables'
members left out), its view (`FromValue.view`), and reads that part exactly: for a type whose
instances are lawful (`LawfulValue`), a value reads as `a` exactly when its view is what `a` writes,
a valid value that the view keeps whole; a view leaves out only what none of the type's values could
be read from, so what a type reads from a value is the most the value says about it. Typed decoding
reads a canonical text and then the value it holds as the type, so it takes texts with keys that the
type does not see, as a newer writer adds them, and texts without its optional keys. Each of the library's
instances writes the value its codec law states and reads exactly what that law states: a scalar the
value it writes (`ExactCodec`), and a container (an array, a list, a pair, an option, a dictionary
`Std.ExtTreeMap String α` with its keys increasing) the values whose parts its parts read; a float
is finite (`FiniteFloat`) and written as the shortest decimal that reads back as it, the nearest of
those, ties to an even last digit, while NaN and the infinities are not JSON numbers, so no codec
writes them; derived instances, also of types that hold themselves directly, in a structure's
field, or inside arrays, lists, options and pairs, write the shapes their examples state, see the
keys their examples state and no others, and are lawful; a derived sum is written in one of four
styles, externally tagged (a constructor's name, or a table of one key, its name, holding its
arguments), internally tagged (a table holding its name under a key, beside its named arguments,
`Value.keepTagged`), adjacently tagged (a table holding its name under one key and its arguments
under another, `Value.keepAdjacent`), or untagged (its arguments alone, told apart by their kind or
by a key no other constructor writes, a value that two of them could be read as neither,
`Value.keepUnique`), and the examples state one of each; and
dates and times are written in one RFC 3339 form each and read in that form only.
-/

namespace ExactJSON

universe u v w

def Value.render : Value → String := sorry

def Reader : Type := sorry

def Reader.start : Spelling → Nat → Reader := sorry

def Reader.step : Reader → UInt8 → Except ReadError Reader := sorry

def Reader.finish : Reader → Except ReadError Value := sorry

def Value.read : Spelling → Nat → ByteArray → Except ReadError Value := sorry

def Value.renderLines : Array Value → String := sorry

def Value.readLines : Spelling → Nat → ByteArray → Except String (Array Value) := sorry

def encode {α : Type u} [ToValue α] : α → String := sorry

def decode {α : Type u} [FromValue α] : Nat → ByteArray → Except String α := sorry

def encodeLines {α : Type u} [ToValue α] : Array α → String := sorry

def decodeLines {α : Type u} [FromValue α] : Nat → ByteArray → Except String (Array α) := sorry

def Lines (σ : Type u) : Type u := sorry

def Lines.start {σ : Type u} : σ → Lines σ := sorry

def Lines.step {σ : Type u} {ε : Type v} {β : Type w} :
    (σ → UInt8 → Except ε σ) → (σ → Except ε β) → Lines σ → UInt8 → Lines σ × Option (Except ε β) := sorry

def Lines.finish {σ : Type u} {ε : Type v} {β : Type w} :
    (σ → UInt8 → Except ε σ) → (σ → Except ε β) → Lines σ → Option (Except ε β) := sorry

instance Value.instDecidableEq : DecidableEq Value := sorry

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
    Value.read sp maxDepth b = b.foldlM Reader.step (Reader.start sp maxDepth) >>= Reader.finish := by
  sorry

theorem read_begins (sp : Spelling) (maxDepth : Nat) (p : ByteArray) :
    (∃ r, p.foldlM Reader.step (Reader.start sp maxDepth) = .ok r) ↔ sp.Begins maxDepth p := by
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

theorem lines_stream {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ)
    (finish : σ → Except ε β) (s₀ : σ) (lines : List (List UInt8)) (rest : List UInt8) (hlines : ∀ l ∈ lines, 10 ∉ l)
    (hrest : 10 ∉ rest) :
    (Lines.outputs (Lines.step step finish) (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest)).2 =
      lines.map fun l => (l.foldlM step s₀).bind finish := by
  sorry

theorem lines_finish {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ)
    (finish : σ → Except ε β) (s₀ : σ) (lines : List (List UInt8)) (rest : List UInt8) (hlines : ∀ l ∈ lines, 10 ∉ l)
    (hrest : 10 ∉ rest) :
    Lines.finish step finish
        (Lines.outputs (Lines.step step finish) (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest)).1 =
      if rest = [] then none else some ((rest.foldlM step s₀).bind finish) := by
  sorry

theorem lines_reset {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ)
    (finish : σ → Except ε β) (s₀ : σ) (p : List UInt8) :
    (Lines.outputs (Lines.step step finish) (Lines.start s₀) (p ++ [10])).1 = Lines.start s₀ := by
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

@[kills read_spelling] theorem read_spelling_rejects_null :
    ¬ ∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray) (v : Value),
      (fun (_ : Spelling) (_ : Nat) (_ : ByteArray) => (Except.ok Value.null : Except ReadError Value)) sp maxDepth b =
          .ok v ↔ sp.Spells b v ∧ v.depth ≤ maxDepth := by
  sorry

@[kills read_streams] theorem read_streams_rejects_constant :
    ¬ ∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
      (fun (_ : Spelling) (_ : Nat) (_ : ByteArray) => (Except.error ⟨0, ""⟩ : Except ReadError Value)) sp maxDepth b =
        b.foldlM (fun (r : Unit) (_ : UInt8) => (Except.ok r : Except ReadError Unit))
            ((fun (_ : Spelling) (_ : Nat) => ()) sp maxDepth) >>=
          (fun (_ : Unit) => (Except.ok Value.null : Except ReadError Value)) := by
  sorry

@[kills read_begins] theorem read_begins_rejects_constant :
    ¬ ∀ (sp : Spelling) (maxDepth : Nat) (p : ByteArray),
      (∃ r : Unit, p.foldlM (fun (r : Unit) (_ : UInt8) => (Except.ok r : Except ReadError Unit))
          ((fun (_ : Spelling) (_ : Nat) => ()) sp maxDepth) = .ok r) ↔ sp.Begins maxDepth p := by
  sorry

@[kills read_refuses] theorem read_refuses_rejects_start :
    ¬ ∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray) (e : ReadError),
      (fun (_ : Spelling) (_ : Nat) (_ : ByteArray) => (Except.error ⟨0, ""⟩ : Except ReadError Value)) sp maxDepth b =
          .error e →
        e.offset ≤ b.size ∧ sp.Begins maxDepth (b.extract 0 e.offset) ∧
          (e.offset < b.size → ¬ sp.Begins maxDepth (b.extract 0 (e.offset + 1))) := by
  sorry

@[kills encode_eq] theorem encode_eq_rejects_empty :
    ¬ ∀ {α : Type u} [ToValue α] (a : α), (fun {β : Type u} [ToValue β] (_ : β) => "") a = (toValue a).render := by
  sorry

@[kills decode_eq] theorem decode_eq_rejects_failure :
    ¬ ∀ {α : Type u} [FromValue α] (maxDepth : Nat) (b : ByteArray) (a : α),
      (fun {β : Type u} [FromValue β] (_ : Nat) (_ : ByteArray) => (Except.error "" : Except String β))
          maxDepth b = .ok a ↔
        ∃ v, Value.read .canonical maxDepth b = .ok v ∧ fromValue? v = .ok a := by
  sorry

@[kills readLines_framing] theorem readLines_framing_rejects_empty :
    ¬ ∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray) (vs : Array Value),
      (fun (_ : Spelling) (_ : Nat) (_ : ByteArray) => (Except.ok #[] : Except String (Array Value))) sp maxDepth b =
          .ok vs ↔
        ∃ lines : List ByteArray, b.data.toList = (lines.map fun l => l.data.toList ++ [10]).flatten ∧
          (∀ l ∈ lines, 10 ∉ l.data.toList) ∧ lines.mapM (Value.read sp maxDepth) = .ok vs.toList := by
  sorry

@[kills decodeLines_eq] theorem decodeLines_eq_rejects_failure :
    ¬ ∀ {α : Type u} [FromValue α] (maxDepth : Nat) (b : ByteArray) (as : Array α),
      (fun {β : Type u} [FromValue β] (_ : Nat) (_ : ByteArray) =>
          (Except.error "" : Except String (Array β))) maxDepth b = .ok as ↔
        ∃ vs, Value.readLines .canonical maxDepth b = .ok vs ∧ vs.toList.mapM fromValue? = .ok as.toList := by
  sorry

@[kills lines_stream] theorem lines_stream_rejects_silent :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (lines : List (List UInt8)) (rest : List UInt8), (∀ l ∈ lines, 10 ∉ l) → 10 ∉ rest →
      (Lines.outputs
          ((fun {σ : Type u} {ε : Type v} {β : Type w} (_ : σ → UInt8 → Except ε σ) (_ : σ → Except ε β)
              (l : Lines σ) (_ : UInt8) => ((l, none) : Lines σ × Option (Except ε β))) step finish)
          (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest)).2 =
        lines.map fun l => (l.foldlM step s₀).bind finish := by
  sorry

@[kills lines_stream] theorem lines_stream_rejects_at_end :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (lines : List (List UInt8)) (rest : List UInt8), (∀ l ∈ lines, 10 ∉ l) → 10 ∉ rest →
      (Lines.outputs
          ((fun {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β)
              (l : Lines σ) (x : UInt8) => (((Lines.step step finish l x).1, none) : Lines σ × Option (Except ε β)))
            step finish)
          (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest)).2 =
        lines.map fun l => (l.foldlM step s₀).bind finish := by
  sorry

@[kills lines_stream] theorem lines_stream_rejects_unrestarted :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (lines : List (List UInt8)) (rest : List UInt8), (∀ l ∈ lines, 10 ∉ l) → 10 ∉ rest →
      (@Lines.outputs ((fun (τ : Type u) => τ) σ) (Except ε β)
          ((fun {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β)
              (s : σ) (x : UInt8) =>
            ((if x = 10 then (s, some (finish s)) else ((step s x).toOption.getD s, none)) :
              σ × Option (Except ε β))) step finish)
          ((fun {σ : Type u} (s : σ) => s) s₀) ((lines.map (· ++ [10])).flatten ++ rest)).2 =
        lines.map fun l => (l.foldlM step s₀).bind finish := by
  sorry

@[kills lines_finish] theorem lines_finish_rejects_none :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (lines : List (List UInt8)) (rest : List UInt8), (∀ l ∈ lines, 10 ∉ l) → 10 ∉ rest →
      (fun {σ : Type u} {ε : Type v} {β : Type w} (_ : σ → UInt8 → Except ε σ) (_ : σ → Except ε β) (_ : Lines σ) =>
          (none : Option (Except ε β))) step finish
          (Lines.outputs (Lines.step step finish) (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest)).1 =
        if rest = [] then none else some ((rest.foldlM step s₀).bind finish) := by
  sorry

@[kills lines_reset] theorem lines_reset_rejects_counting :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (p : List UInt8),
      (@Lines.outputs ((fun (_ : Type u) => ULift.{u} Nat) σ) (Except ε β)
          ((fun {σ : Type u} {ε : Type v} {β : Type w} (_ : σ → UInt8 → Except ε σ) (_ : σ → Except ε β)
              (n : ULift.{u} Nat) (x : UInt8) =>
            ((if x = 10 then (⟨n.down + 1⟩, none) else (n, none)) : ULift.{u} Nat × Option (Except ε β))) step finish)
          ((fun {σ : Type u} (_ : σ) => (⟨0⟩ : ULift.{u} Nat)) s₀) (p ++ [10])).1 =
        (fun {σ : Type u} (_ : σ) => (⟨0⟩ : ULift.{u} Nat)) s₀ := by
  sorry

@[kills lines_reset] theorem lines_reset_rejects_keeping_bytes :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (p : List UInt8),
      (@Lines.outputs ((fun (_ : Type u) => ULift.{u} (List UInt8)) σ) (Except ε β)
          ((fun {σ : Type u} {ε : Type v} {β : Type w} (_ : σ → UInt8 → Except ε σ) (_ : σ → Except ε β)
              (bs : ULift.{u} (List UInt8)) (x : UInt8) =>
            ((⟨bs.down ++ [x]⟩, none) : ULift.{u} (List UInt8) × Option (Except ε β))) step finish)
          ((fun {σ : Type u} (_ : σ) => (⟨[]⟩ : ULift.{u} (List UInt8))) s₀) (p ++ [10])).1 =
        (fun {σ : Type u} (_ : σ) => (⟨[]⟩ : ULift.{u} (List UInt8))) s₀ := by
  sorry

@[kills lines_reset] theorem lines_reset_rejects_unrestarted :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (p : List UInt8),
      (@Lines.outputs ((fun (τ : Type u) => τ) σ) (Except ε β)
          ((fun {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β)
              (s : σ) (x : UInt8) =>
            ((if x = 10 then (s, some (finish s)) else ((step s x).toOption.getD s, none)) :
              σ × Option (Except ε β))) step finish)
          ((fun {σ : Type u} (s : σ) => s) s₀) (p ++ [10])).1 =
        (fun {σ : Type u} (s : σ) => s) s₀ := by
  sorry

@[kills read_render_sorted] theorem read_render_sorted_rejects_null :
    ¬ ∀ (v w : Value), Rfc8259.Text ((fun (_ : Value) => "null") v).toList w ↔ v.Distinct ∧ w = v.sorted := by
  sorry

@[kills render_no_control] theorem render_no_control_rejects_newline :
    ¬ ∀ (v : Value), ∀ c ∈ ((fun (_ : Value) => "\n") v).toList, mustEscape c = false := by
  sorry

@[kills render_composes] theorem render_composes_rejects_null :
    ¬ ∀ (v : Value), (fun (_ : Value) => "null") v = write v := by
  sorry

@[kills codec_string] theorem codec_string_rejects_null :
    ¬ @ExactCodec String ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ Value.string := by
  sorry

@[kills codec_bool] theorem codec_bool_rejects_null :
    ¬ @ExactCodec Bool ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ Value.boolean := by
  sorry

@[kills codec_int] theorem codec_int_rejects_null :
    ¬ @ExactCodec Int ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ Value.integer := by
  sorry

@[kills codec_nat] theorem codec_nat_rejects_null :
    ¬ @ExactCodec Nat ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun n : Nat => Value.integer n) := by
  sorry

@[kills codec_uInt8] theorem codec_uInt8_rejects_null :
    ¬ @ExactCodec UInt8 ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun n : UInt8 => Value.integer n.toNat) := by
  sorry

@[kills codec_uInt16] theorem codec_uInt16_rejects_null :
    ¬ @ExactCodec UInt16 ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun n : UInt16 => Value.integer n.toNat) := by
  sorry

@[kills codec_uInt32] theorem codec_uInt32_rejects_null :
    ¬ @ExactCodec UInt32 ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun n : UInt32 => Value.integer n.toNat) := by
  sorry

@[kills codec_uInt64] theorem codec_uInt64_rejects_null :
    ¬ @ExactCodec UInt64 ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun n : UInt64 => Value.integer n.toNat) := by
  sorry

@[kills codec_int8] theorem codec_int8_rejects_null :
    ¬ @ExactCodec Int8 ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun n : Int8 => Value.integer n.toInt) := by
  sorry

@[kills codec_int16] theorem codec_int16_rejects_null :
    ¬ @ExactCodec Int16 ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun n : Int16 => Value.integer n.toInt) := by
  sorry

@[kills codec_int32] theorem codec_int32_rejects_null :
    ¬ @ExactCodec Int32 ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun n : Int32 => Value.integer n.toInt) := by
  sorry

@[kills codec_int64] theorem codec_int64_rejects_null :
    ¬ @ExactCodec Int64 ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun n : Int64 => Value.integer n.toInt) := by
  sorry

@[kills codec_decimal] theorem codec_decimal_rejects_null :
    ¬ @ExactCodec Decimal ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ Value.decimal := by
  sorry

@[kills codec_char] theorem codec_char_rejects_null :
    ¬ @ExactCodec Char ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun c : Char => Value.string (String.singleton c)) := by
  sorry

@[kills codec_finiteFloat] theorem codec_finiteFloat_rejects_null :
    ¬ ∀ (x : FiniteFloat),
      (∃ d : Decimal, @toValue FiniteFloat ⟨fun _ => .null⟩ x = .decimal d ∧ d.IsShortest x.val) ∧
        ∀ w : Value, @fromValue? FiniteFloat ⟨fun _ => .error "", id⟩ w = .ok x ↔
          w = @toValue FiniteFloat ⟨fun _ => .null⟩ x := by
  sorry

@[kills codec_array] theorem codec_array_rejects_null :
    ¬ ∀ {α : Type u} [ToValue α] [FromValue α] (xs : Array α),
      @toValue (Array α) ((fun {β : Type u} [ToValue β] => (⟨fun _ => .null⟩ : ToValue (Array β))) (β := α)) xs =
          .array (xs.map toValue) ∧
        ∀ w : Value, @fromValue? (Array α) ((fun {β : Type u} [FromValue β] => (⟨fun _ => .error "", id⟩ : FromValue (Array β))) (β := α)) w = .ok xs ↔
          ∃ vs : Array Value, w = .array vs ∧ vs.toList.mapM fromValue? = .ok xs.toList := by
  sorry

@[kills codec_list] theorem codec_list_rejects_null :
    ¬ ∀ {α : Type u} [ToValue α] [FromValue α] (xs : List α),
      @toValue (List α) ((fun {β : Type u} [ToValue β] => (⟨fun _ => .null⟩ : ToValue (List β))) (β := α)) xs =
          .array (xs.map toValue).toArray ∧
        ∀ w : Value, @fromValue? (List α) ((fun {β : Type u} [FromValue β] => (⟨fun _ => .error "", id⟩ : FromValue (List β))) (β := α)) w = .ok xs ↔
          ∃ vs : Array Value, w = .array vs ∧ vs.toList.mapM fromValue? = .ok xs := by
  sorry

@[kills codec_prod] theorem codec_prod_rejects_null :
    ¬ ∀ {α β : Type u} [ToValue α] [ToValue β] [FromValue α] [FromValue β] (a : α) (b : β),
      @toValue (α × β) ((fun {γ δ : Type u} [ToValue γ] [ToValue δ] => (⟨fun _ => .null⟩ : ToValue (γ × δ))) (γ := α) (δ := β)) (a, b) =
          .array #[toValue a, toValue b] ∧
        ∀ w : Value, @fromValue? (α × β) ((fun {γ δ : Type u} [FromValue γ] [FromValue δ] => (⟨fun _ => .error "", id⟩ : FromValue (γ × δ))) (γ := α) (δ := β)) w = .ok (a, b) ↔
          ∃ va vb : Value, w = .array #[va, vb] ∧ fromValue? va = .ok a ∧ fromValue? vb = .ok b := by
  sorry

@[kills codec_option] theorem codec_option_rejects_constant :
    ¬ ∀ {α : Type u} [ToValue α] [FromValue α] [NotNull α] (o : Option α),
      @toValue (Option α) ((fun {β : Type u} [ToValue β] [NotNull β] => (⟨fun _ => .null⟩ : ToValue (Option β))) (β := α)) o =
          (match o with | none => .null | some a => toValue a) ∧
        ∀ w : Value, @fromValue? (Option α) ((fun {β : Type u} [ToValue β] [FromValue β] [NotNull β] => (⟨fun _ => .ok none, id⟩ : FromValue (Option β))) (β := α)) w = .ok o ↔
          (match o with | none => w = .null | some a => w ≠ .null ∧ fromValue? w = .ok a) := by
  sorry

@[kills codec_extTreeMap] theorem codec_extTreeMap_rejects_null :
    ¬ ∀ {α : Type u} [ToValue α] [FromValue α] (m : Std.ExtTreeMap String α compare),
      @toValue (Std.ExtTreeMap String α) ((fun {β : Type u} [ToValue β] => (⟨fun _ => .null⟩ : ToValue (Std.ExtTreeMap String β))) (β := α)) m =
          .table (m.toList.map fun (k, a) => (k, toValue a)).toArray ∧
        ∀ w : Value, @fromValue? (Std.ExtTreeMap String α) ((fun {β : Type u} [FromValue β] => (⟨fun _ => .error "", id⟩ : FromValue (Std.ExtTreeMap String β))) (β := α)) w = .ok m ↔
          ∃ ms : Array (String × Value), w = .table ms ∧ ms.toList.mapM (fun (k, v) => (k, ·) <$> fromValue? v) = .ok m.toList := by
  sorry

@[kills renderLines_eq] theorem renderLines_eq_rejects_empty :
    ¬ ∀ (vs : Array Value), (fun (_ : Array Value) => "") vs = String.join (vs.toList.map fun v => v.render ++ "\n") := by
  sorry

@[kills encodeLines_eq] theorem encodeLines_eq_rejects_constant :
    ¬ ∀ {α : Type u} [ToValue α] (as : Array α),
      (fun {β : Type u} [ToValue β] (_ : Array β) => "x") as = (fun (_ : Array Value) => "") (as.map toValue) := by
  sorry

@[kills dateTime_parse] theorem dateTime_parse_rejects_none :
    ¬ ∀ (s : String) (d : DateTime), (fun (_ : String) => (none : Option DateTime)) s = some d ↔ d.text = s := by
  sorry

@[kills codec_localDate] theorem codec_localDate_rejects_null :
    ¬ @ExactCodec LocalDate ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun d : LocalDate => Value.string d.text) := by
  sorry

@[kills codec_localTime] theorem codec_localTime_rejects_null :
    ¬ @ExactCodec LocalTime ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun t : LocalTime => Value.string t.text) := by
  sorry

@[kills codec_localDateTime] theorem codec_localDateTime_rejects_null :
    ¬ @ExactCodec LocalDateTime ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun dt : LocalDateTime => Value.string dt.text) := by
  sorry

@[kills codec_offsetDateTime] theorem codec_offsetDateTime_rejects_null :
    ¬ @ExactCodec OffsetDateTime ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun dt : OffsetDateTime => Value.string dt.text) := by
  sorry

@[kills codec_dateTime] theorem codec_dateTime_rejects_null :
    ¬ @ExactCodec DateTime ⟨fun _ => .null⟩ ⟨fun _ => .error "", id⟩ (fun d : DateTime => Value.string d.text) := by
  sorry

@[kills codec_point] theorem codec_point_rejects_null :
    ¬ ∀ (p : Example.Point),
      @toValue Example.Point ⟨fun _ => .null⟩ p = .table ((match p.label? with | none => #[] | some l => #[("label", toValue l)]) ++
        #[("x", toValue p.x), ("y", toValue p.y)]) := by
  sorry

@[kills codec_shape] theorem codec_shape_rejects_null :
    ¬ ∀ (s : Example.Shape),
      @toValue Example.Shape ⟨fun _ => .null⟩ s = (match s with
        | .dot => .string "dot"
        | .circle r => .table #[("circle", .table #[("radius", toValue r)])]
        | .rect w h => .table #[("rect", .table #[("height", toValue h), ("width", toValue w)])]
        | .tagged n => .table #[("tagged", toValue n)]
        | .pair n t => .table #[("pair", .array #[toValue n, toValue t])]
        | .scaled f inner =>
          .table #[("scaled", .table #[("factor", toValue f), ("inner", @toValue Example.Shape ⟨fun _ => .null⟩ inner)])]) := by
  sorry

@[kills codec_envelope] theorem codec_envelope_rejects_null :
    ¬ ∀ (e : Example.Envelope),
      @toValue Example.Envelope ⟨fun _ => .null⟩ e = .table (#[("id", toValue e.id)] ++
        (match e.note? with | none => #[] | some none => #[("note", .null)] | some (some n) => #[("note", toValue n)]) ++
        #[("shape", toValue e.shape)]) := by
  sorry

@[kills codec_outline] theorem codec_outline_rejects_null :
    ¬ ∀ (o : Example.Outline),
      @toValue Example.Outline ⟨fun _ => .null⟩ o = (match o with
        | .item t => .table #[("item", .table #[("title", toValue t)])]
        | .part t cs => .table #[("part", .table #[("children",
            @toValue (Array Example.Outline) (@instToValueArray Example.Outline ⟨fun _ => .null⟩) cs),
            ("title", toValue t)])]) := by
  sorry

@[kills codec_thread] theorem codec_thread_rejects_null :
    ¬ ∀ (t : Example.Thread),
      @toValue Example.Thread ⟨fun _ => .null⟩ t = .table ((match t.reply? with
        | none => #[]
        | some r => #[("reply", @toValue Example.Thread ⟨fun _ => .null⟩ r)]) ++ #[("text", toValue t.text)]) := by
  sorry

@[kills lawful_examples] theorem lawful_examples_rejects_failure :
    ¬ (@LawfulValue Example.Point Example.instToValuePoint ⟨fun _ => .error "", id⟩ ∧ LawfulValue Example.Shape ∧
      LawfulValue Example.Envelope ∧ LawfulValue Example.Outline ∧ LawfulValue Example.Thread) := by
  sorry

@[kills view_point] theorem view_point_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Point ⟨fun _ => .error "", id⟩ w =
      Value.keepWith [("label", id), ("x", id), ("y", id)] w := by
  sorry

@[kills view_point] theorem view_point_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Point ⟨fun _ => .error "", Value.keepWith [("x", id), ("y", id)]⟩ w =
      Value.keepWith [("label", id), ("x", id), ("y", id)] w := by
  sorry

@[kills view_shape] theorem view_shape_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Shape ⟨fun _ => .error "", id⟩ w = Value.keepWith
      [("circle", Value.keepWith [("radius", id)]), ("dot", id), ("pair", id),
        ("rect", Value.keepWith [("height", id), ("width", id)]),
        ("scaled", Value.keepWith [("factor", id), ("inner", @FromValue.view Example.Shape ⟨fun _ => .error "", id⟩)]),
        ("tagged", id)] w := by
  sorry

@[kills view_shape] theorem view_shape_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Shape ⟨fun _ => .error "", Value.keepWith [("circle", id)]⟩ w =
      Value.keepWith [("circle", Value.keepWith [("radius", id)]), ("dot", id), ("pair", id),
        ("rect", Value.keepWith [("height", id), ("width", id)]),
        ("scaled", Value.keepWith [("factor", id),
          ("inner", @FromValue.view Example.Shape ⟨fun _ => .error "", Value.keepWith [("circle", id)]⟩)]),
        ("tagged", id)] w := by
  sorry

@[kills view_envelope] theorem view_envelope_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Envelope ⟨fun _ => .error "", id⟩ w =
      Value.keepWith [("id", id), ("note", id), ("shape", FromValue.view (α := Example.Shape))] w := by
  sorry

@[kills view_envelope] theorem view_envelope_rejects_dropped :
    ¬ ∀ (w : Value),
      @FromValue.view Example.Envelope ⟨fun _ => .error "",
          Value.keepWith [("id", id), ("shape", FromValue.view (α := Example.Shape))]⟩ w =
        Value.keepWith [("id", id), ("note", id), ("shape", FromValue.view (α := Example.Shape))] w := by
  sorry

@[kills view_outline] theorem view_outline_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Outline ⟨fun _ => .error "", id⟩ w =
      Value.keepWith [("item", Value.keepWith [("title", id)]),
        ("part", Value.keepWith [("children",
          @FromValue.view (Array Example.Outline) (@instFromValueArray Example.Outline ⟨fun _ => .error "", id⟩)),
          ("title", id)])] w := by
  sorry

@[kills view_outline] theorem view_outline_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Outline ⟨fun _ => .error "", Value.keepWith [("item", id)]⟩ w =
      Value.keepWith [("item", Value.keepWith [("title", id)]),
        ("part", Value.keepWith [("children", @FromValue.view (Array Example.Outline)
          (@instFromValueArray Example.Outline ⟨fun _ => .error "", Value.keepWith [("item", id)]⟩)),
          ("title", id)])] w := by
  sorry

@[kills view_thread] theorem view_thread_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Thread ⟨fun _ => .error "", id⟩ w =
      Value.keepWith [("reply", @FromValue.view Example.Thread ⟨fun _ => .error "", id⟩), ("text", id)] w := by
  sorry

@[kills view_thread] theorem view_thread_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Thread ⟨fun _ => .error "", Value.keepWith [("text", id)]⟩ w =
      Value.keepWith [("reply", @FromValue.view Example.Thread ⟨fun _ => .error "", Value.keepWith [("text", id)]⟩),
        ("text", id)] w := by
  sorry

@[kills codec_event] theorem codec_event_rejects_null :
    ¬ ∀ (e : Example.Event),
      @toValue Example.Event ⟨fun _ => .null⟩ e = (match e with
        | .opened p => .table #[("kind", .string "opened"), ("path", toValue p)]
        | .closed p c => .table #[("code", toValue c), ("kind", .string "closed"), ("path", toValue p)]
        | .ping => .table #[("kind", .string "ping")]) := by
  sorry

@[kills codec_call] theorem codec_call_rejects_null :
    ¬ ∀ (c : Example.Call),
      @toValue Example.Call ⟨fun _ => .null⟩ c = (match c with
        | .move s t => .table #[("method", .string "move"), ("params", .table #[("source", toValue s), ("target", toValue t)])]
        | .echo s => .table #[("method", .string "echo"), ("params", toValue s)]
        | .exit => .table #[("method", .string "exit")]) := by
  sorry

@[kills codec_ref] theorem codec_ref_rejects_null :
    ¬ ∀ (r : Example.Ref),
      @toValue Example.Ref ⟨fun _ => .null⟩ r = (match r with
        | .name s => toValue s
        | .number n => toValue n) := by
  sorry

@[kills codec_outcome] theorem codec_outcome_rejects_null :
    ¬ ∀ (o : Example.Outcome),
      @toValue Example.Outcome ⟨fun _ => .null⟩ o = (match o with
        | .ok n => .table #[("result", toValue n)]
        | .fail e => .table #[("error", toValue e)]) := by
  sorry

@[kills lawful_styles] theorem lawful_styles_rejects_failure :
    ¬ (@LawfulValue Example.Event Example.instToValueEvent ⟨fun _ => .error "", id⟩ ∧ LawfulValue Example.Call ∧
      LawfulValue Example.Ref ∧ LawfulValue Example.Outcome) := by
  sorry

@[kills view_event] theorem view_event_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Event ⟨fun _ => .error "", id⟩ w = Value.keepTagged "kind"
      [("closed", [("code", id), ("kind", id), ("path", id)]), ("opened", [("kind", id), ("path", id)]),
        ("ping", [("kind", id)])] w := by
  sorry

@[kills view_event] theorem view_event_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Event ⟨fun _ => .error "", Value.keepTagged "kind"
        [("closed", [("code", id), ("kind", id)]), ("opened", [("kind", id), ("path", id)]), ("ping", [("kind", id)])]⟩ w =
      Value.keepTagged "kind"
        [("closed", [("code", id), ("kind", id), ("path", id)]), ("opened", [("kind", id), ("path", id)]),
          ("ping", [("kind", id)])] w := by
  sorry

@[kills view_call] theorem view_call_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Call ⟨fun _ => .error "", id⟩ w = Value.keepAdjacent "method" "params"
      [("echo", id), ("exit", id), ("move", Value.keepWith [("source", id), ("target", id)])] w := by
  sorry

@[kills view_call] theorem view_call_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Call ⟨fun _ => .error "", Value.keepAdjacent "method" "params"
        [("echo", id), ("exit", id), ("move", Value.keepWith [("source", id)])]⟩ w =
      Value.keepAdjacent "method" "params"
        [("echo", id), ("exit", id), ("move", Value.keepWith [("source", id), ("target", id)])] w := by
  sorry

@[kills view_ref] theorem view_ref_rejects_emptied :
    ¬ ∀ (w : Value), @FromValue.view Example.Ref ⟨fun _ => .error "", Value.keepWith []⟩ w =
      Value.keepUnique [(Value.kindIs .string, id), (Value.kindIs .integer, id)] w := by
  sorry

@[kills view_outcome] theorem view_outcome_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Outcome ⟨fun _ => .error "", id⟩ w = Value.keepUnique
      [(Value.hasKey "error", Value.keepWith [("error", id)]), (Value.hasKey "result", Value.keepWith [("result", id)])] w := by
  sorry

@[kills view_outcome] theorem view_outcome_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Outcome ⟨fun _ => .error "", Value.keepUnique
        [(Value.hasKey "error", Value.keepWith [("error", id)]), (Value.hasKey "result", Value.keepWith [])]⟩ w =
      Value.keepUnique
        [(Value.hasKey "error", Value.keepWith [("error", id)]), (Value.hasKey "result", Value.keepWith [("result", id)])] w := by
  sorry

@[kills view_outcome] theorem view_outcome_rejects_first :
    ¬ ∀ (w : Value), @FromValue.view Example.Outcome ⟨fun _ => .error "", fun w =>
        match [(Value.hasKey "error", Value.keepWith [("error", id)]),
          (Value.hasKey "result", Value.keepWith [("result", id)])].find? (·.1 w) with
        | some (_, f) => f w
        | none => w⟩ w =
      Value.keepUnique
        [(Value.hasKey "error", Value.keepWith [("error", id)]), (Value.hasKey "result", Value.keepWith [("result", id)])] w := by
  sorry

@[consistent] theorem world_consistent :
    ∃ (readNanos : Spelling → Nat → ByteArray → Nat) (readInstructions : Spelling → Nat → ByteArray → Nat)
      (renderInstructions : Value → Nat) (streamInstructions : Spelling → Nat → ByteArray → Nat),
      (∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray), readNanos sp maxDepth b ≤ Native.timeBound b.size) ∧
      (∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
        readInstructions sp maxDepth b ≤ Native.workBound (Native.work b)) ∧
      (∀ (v : Value), renderInstructions v ≤ Native.workBound (Native.work (write v).toUTF8)) ∧
      (∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
        streamInstructions sp maxDepth b ≤ Native.workBound (Native.lineWork b)) := by
  sorry

@[witness read_refuses] theorem read_refuses_applies :
    ∃ (sp : Spelling), ∃ (maxDepth : Nat), ∃ (b : ByteArray), ∃ (e : ReadError), Value.read sp maxDepth b = .error e := by
  sorry

@[witness render_no_control] theorem render_no_control_applies :
    ∃ (v : Value), ∃ (c : Char), c ∈ v.render.toList := by
  sorry

end ExactJSON
