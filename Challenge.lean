module

public import ExactJSON.Kills
public import ExactJSON.YAML.Grammar
public import ExactJSON.TOML.Grammar
public import ExactJSON.Patch.Spec
meta import SoftwareChallenge

/-!
# ExactJSON

What ExactJSON promises, for the program `exactjson` and the library: the holes are the code that reads, writes,
answers and patches; each headline states what one hole does, against a spec of the owner's modules (`readSpec`,
`write`, the grammars of YAML and TOML, `respond`, `output`, `diffSpec`); each kill shows a wrong implementation that
the headline rejects.
-/

public section

namespace ExactJSON

universe u w

/-! ## JSON -/

/-- The canonical text of a value. -/
def Value.render : Value → String := sorry

/-- The reader of one JSON text, of a value nested at most `maxDepth` deep, that takes its bytes as they arrive. -/
def Value.reader : Nat → ByteReader.{0} ReadError Value := sorry

/-- The reader of JSON Lines that reads each line by a reader of one text. -/
def ByteReader.lines {ε : Type} {β : Type w} : ByteReader.{u} ε β → FramedReader.{u} (FrameError ε) β := sorry

/-- The reader of a JSON text sequence (RFC 7464) that reads each element by a reader of one text. -/
def ByteReader.seq {ε : Type} {β : Type w} : ByteReader.{u} ε β → FramedReader.{u} (FrameError ε) β := sorry

/-- `render` writes the canonical text that `write` spells out. -/
theorem render_eq (v : Value) : v.render = write v := by
  sorry

/-- The reader reads what `readSpec` says: the value of a JSON text within the bound, or where and why no such text
goes on. -/
theorem reader_run (maxDepth : Nat) (b : ByteArray) : (Value.reader maxDepth).run b = readSpec maxDepth b := by
  sorry

/-- The reader takes the bytes that a JSON text within the bound begins with, and refuses the first byte that none goes
on with, as it arrives. -/
theorem read_begins (maxDepth : Nat) (p : ByteArray) :
    (∃ s, p.data.toList.foldlM (Value.reader maxDepth).step (Value.reader maxDepth).start = .ok s) ↔
      Begins maxDepth p := by
  sorry

/-- The reader of JSON Lines reads each line as `r` does, as `readEachLine` cuts them. -/
theorem lines_stream {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (b : ByteArray) :
    r.lines.run b = readEachLine r.run b := by
  sorry

/-- After a line feed, the reader of JSON Lines is as at its start. -/
theorem lines_reset {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (p : List UInt8) :
    (FramedReader.outputs r.lines.step r.lines.start (p ++ [10])).1 = r.lines.start := by
  sorry

/-- The reader of a JSON text sequence reads each element as `r` does, as `readEachElement` cuts them. -/
theorem seq_stream {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (b : ByteArray) :
    r.seq.run b = readEachElement r.run b := by
  sorry

/-- After a record separator, the reader of a JSON text sequence is as after the first. -/
theorem seq_reset {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (p : List UInt8) :
    (FramedReader.outputs r.seq.step r.seq.start (p ++ [30])).1 =
      (FramedReader.outputs r.seq.step r.seq.start [30]).1 := by
  sorry

theorem render_eq_rejects_null : kill render_eq (Value.render := fun _ => "null") := by
  intro h
  have := h (.boolean true)
  simp [write] at this

theorem reader_run_rejects_failure :
    kill reader_run (Value.reader := fun _ =>
      { State := Unit, start := (), step := fun _ _ => .error ⟨0, ""⟩, finish := fun _ => .error ⟨0, ""⟩ }) := by
  intro h
  have := (h 0 ⟨#[49]⟩).trans (readSpec_one 0)
  cases this

theorem read_begins_rejects_failure :
    kill read_begins (Value.reader := fun _ =>
      { State := Unit, start := (), step := fun _ _ => .error ⟨0, ""⟩, finish := fun _ => .error ⟨0, ""⟩ }) := by
  intro h
  obtain ⟨_, hs⟩ := (h 0 ⟨#[49]⟩).mpr (begins_one 0)
  cases hs

theorem lines_stream_rejects_silent :
    kill lines_stream (ByteReader.lines := fun _ =>
      { State := PUnit, start := ⟨⟩, step := fun s _ => (s, none), finish := fun _ => none }) := by
  intro h
  have := congrArg Array.size ((h unitReader ⟨#[10]⟩).trans (eachLine_one _))
  revert this
  decide

theorem lines_reset_rejects_counting :
    kill lines_reset (ByteReader.lines := fun _ =>
      { State := ULift Nat, start := ⟨0⟩,
        step := fun n x => if x = 10 then (⟨n.down + 1⟩, none) else (n, none), finish := fun _ => none }) := by
  intro h
  have := congrArg ULift.down (h unitReader [])
  revert this
  decide

theorem seq_stream_rejects_silent :
    kill seq_stream (ByteReader.seq := fun _ =>
      { State := PUnit, start := ⟨⟩, step := fun s _ => (s, none), finish := fun _ => none }) := by
  intro h
  have := congrArg Array.size ((h unitReader ⟨#[0]⟩).trans (eachElement_unstarted _ (by decide)))
  revert this
  decide

theorem seq_reset_rejects_counting :
    kill seq_reset (ByteReader.seq := fun _ =>
      { State := ULift Nat, start := ⟨0⟩,
        step := fun n x => if x = 30 then (⟨n.down + 1⟩, none) else (n, none), finish := fun _ => none }) := by
  intro h
  have := congrArg ULift.down (h unitReader [30])
  revert this
  decide

end ExactJSON

/-! ## YAML -/

namespace ExactJSON.YAML

/-- The reader of one YAML text, of a value nested at most `maxDepth` deep. -/
def read : Nat → ByteArray → Except ReadError Value := sorry

/-- The reader reads a text exactly when, by the relations of `ExactJSON/YAML/Grammar.lean`, it holds a value within
the bound, and reads it as that value. -/
theorem read_text (maxDepth : Nat) (b : ByteArray) (v : Value) :
    read maxDepth b = .ok v ↔ Holds b v ∧ v.depth ≤ maxDepth := by
  sorry

/-- The reader reads every JSON text as ExactJSON's reader of JSON does. -/
theorem read_json (maxDepth : Nat) (b : ByteArray) (v : Value) (h : readSpec maxDepth b = .ok v) :
    read maxDepth b = .ok v := by
  sorry

theorem read_text_rejects_empty : kill read_text (read := fun _ _ => .ok (.table .nil)) := by
  intro h
  exact absurd ((h 0 ByteArray.empty (.table .nil)).mp rfl).2 (by decide)

theorem read_json_rejects_failure : kill read_json (read := fun _ _ => .error ⟨0, ""⟩) := by
  intro h
  nomatch h 0 ⟨#[49]⟩ (.integer 1) (readSpec_one 0)

end ExactJSON.YAML

/-! ## TOML -/

namespace ExactJSON.TOML

/-- The reader of one TOML 1.1.0 text, of a table nested at most `maxDepth` deep. -/
def read : Nat → ByteArray → Except ReadError Value := sorry

/-- The reader reads a text exactly when, by the relations of `ExactJSON/TOML/Grammar.lean`, it holds a value within
the bound, and reads it as that value. -/
theorem read_text (maxDepth : Nat) (b : ByteArray) (v : Value) :
    read maxDepth b = .ok v ↔ Holds b v ∧ v.depth ≤ maxDepth := by
  sorry

/-- The values that TOML texts hold within the bound are exactly the tables with no null in them. -/
theorem read_values (maxDepth : Nat) (v : Value) :
    (∃ b, read maxDepth b = .ok v) ↔ (∃ ms, v = .table ms) ∧ noNull v = true ∧ v.depth ≤ maxDepth := by
  sorry

theorem read_text_rejects_empty : kill read_text (read := fun _ _ => .ok (.table .nil)) := by
  intro h
  exact absurd ((h 0 ByteArray.empty (.table .nil)).mp rfl).2 (by decide)

theorem read_values_rejects_empty : kill read_values (read := fun _ _ => .ok (.table .nil)) := by
  intro h
  exact absurd ((h 0 (.table .nil)).mp ⟨ByteArray.empty, rfl⟩).2.2 (by decide)

end ExactJSON.TOML

/-! ## JSON-RPC 2.0 -/

namespace ExactJSON.RPC

/-- A server of JSON-RPC 2.0 over JSON Lines, which calls `handle` on each call that reads as an `α`. -/
def serveLines {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (maxDepth : Nat) : LineServer m := sorry

/-- The server answers each line that its chunks end, in turn, with the text of `respond`'s response to what the line
reads as, if any. -/
theorem serveLines_run {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} [FromValue α]
    (handle : α → m (Except Error Value)) (maxDepth : Nat) (chunks : List ByteArray) :
    (serveLines handle maxDepth).run chunks =
      (fun rs => rs.toArray) <$> ((chunks.flatMap (·.data.toList)).splitOn 10).dropLast.filterMapM
        fun l => (fun r => r.map write) <$> respond handle (readSpec maxDepth ⟨l.toArray⟩) := by
  sorry

theorem serveLines_run_rejects_silent :
    kill serveLines_run
      (serveLines := fun _ _ => { State := Unit, start := (), feed := fun s _ => pure (s, #[]) }) := by
  intro h
  have := congrArg Array.size (@h Id _ _ Nat _ nullHandle 0 [⟨#[49, 10]⟩])
  revert this
  rw [show ((([⟨#[49, 10]⟩] : List ByteArray).flatMap (·.data.toList)).splitOn 10).dropLast = [[49]] by
    simp [List.splitOn_cons_eq_ite_modifyHead]]
  simp [LineServer.run, readSpec_one, respond, respondTo, request?, Value.get?]

end ExactJSON.RPC

/-! ## The program -/

namespace ExactJSON.CLI

/-- What `exactjson` reads its input by: the framing rule, each part read and written as it arrives. -/
def normalizer : FramedReader.{0} (FrameError ReadError) String := sorry

/-- `exactjson` writes what the framing rule says, reading by `readSpec` and writing by `write`. -/
theorem normalizer_run (b : ByteArray) : normalizer.run b = output (readSpec maxDepth) write b := by
  sorry

theorem normalizer_run_rejects_silent :
    kill normalizer_run (normalizer :=
      { State := Unit, start := (), step := fun s _ => (s, none), finish := fun _ => none }) := by
  intro h
  have h1 := congrArg Array.size (h ⟨#[49]⟩)
  rw [output_one] at h1
  exact absurd h1 (by decide)

end ExactJSON.CLI

/-! ## JSON Pointer, JSON Patch -/

namespace ExactJSON

/-- The pointer that a text of JSON Pointer (RFC 6901) is. -/
def Pointer.parse? : String → Option Pointer := sorry

/-- How an operation of JSON Patch (RFC 6902) is read from a value. -/
instance instFromValueOperation : FromValue Operation := sorry

/-- The patch that makes one value another. -/
def Value.diff : Value → Value → Array Operation := sorry

/-- A text parses as the pointer it is the text of. -/
theorem pointer_parse (s : String) (p : Pointer) : Pointer.parse? s = some p ↔ p.text = s := by
  sorry

/-- An operation reads from the members that its `op` takes, ignoring the others, by a lawful instance. -/
theorem lawful_operation :
    (∀ (a : Operation) (w : Value), fromValue? w = .ok a ↔ FromValue.view (α := Operation) w = toValue a) ∧
      (∀ a : Operation, FromValue.view (α := Operation) (toValue a) = toValue a) ∧
      (∀ w : Value, (FromValue.view (α := Operation) w).Part w) ∧
      (∀ (b : Operation) (w : Value),
          (toValue b).Part w ↔ (toValue b).Part (FromValue.view (α := Operation) w)) := by
  sorry

/-- What an operation's reader sees of a value is `Operation.view` of it. -/
theorem view_operation (w : Value) : FromValue.view (α := Operation) w = Operation.view w := by
  sorry

/-- The diff patches the first value into the second. -/
theorem diff_patch (a b : Value) : a.patch (a.diff b) = some b := by
  sorry

/-- The diff of a value and itself is empty. -/
theorem diff_self (a : Value) : a.diff a = #[] := by
  sorry

/-- The diff is the canonical diff that `diffSpec` spells out. -/
theorem diff_eq (a b : Value) : a.diff b = a.diffSpec b := by
  sorry

/-- Values that differ in one place have the diff of that place, below it. -/
theorem diff_local (a b x y : Value) (p : Pointer) (hx : a.at? p = some x) (hb : a.replace? p y = some b) :
    a.diff b = (x.diff y).map (·.under p) := by
  sorry

theorem pointer_parse_rejects_none : kill pointer_parse (Pointer.parse? := fun _ => none) := by
  intro h
  cases (h "" ⟨[]⟩).mpr (by simp [Pointer.text])

theorem lawful_operation_rejects_failure :
    kill lawful_operation (instFromValueOperation := ⟨fun _ => .error "", id⟩) := by
  intro ⟨h, _⟩
  cases (h (.remove ⟨[]⟩) (toValue (Operation.remove ⟨[]⟩))).mpr rfl

theorem view_operation_rejects_whole : kill view_operation (instFromValueOperation := ⟨fun _ => .error "", id⟩) := by
  intro h
  exact absurd (h (.table (.cons "z" rfl .null .nil))) (by decide)

theorem diff_patch_rejects_empty : kill diff_patch (Value.diff := fun _ _ => #[]) := by
  intro h
  have := h .null (.boolean true)
  cases this

theorem diff_self_rejects_root : kill diff_self (Value.diff := fun _ b => #[.replace ⟨[]⟩ b]) := by
  intro h
  have := h .null
  cases this

theorem diff_eq_rejects_root : kill diff_eq (Value.diff := fun _ b => #[.replace ⟨[]⟩ b]) := by
  intro h
  have := h .null .null
  cases this

theorem diff_local_rejects_root :
    kill diff_local (Value.diff := fun a b => if a = b then #[] else #[.replace ⟨[]⟩ b]) := by
  intro h
  have := h (.array ⟨[.null]⟩) (.array ⟨[.boolean true]⟩) .null (.boolean true) ⟨["0"]⟩ (by decide) (by decide)
  dsimp only at this
  rw [ite_eq_right (by decide), ite_eq_right (by decide), List.map_toArray] at this
  cases this

end ExactJSON
