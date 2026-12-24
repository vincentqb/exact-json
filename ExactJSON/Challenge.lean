module

public import ExactJSON.Kills
public import ExactJSON.YAML.Grammar
public import ExactJSON.TOML.Grammar
public import ExactJSON.Patch.Spec
meta import SoftwareChallenge

public section

namespace ExactJSON

universe u w

def Value.render : Value → String := sorry

def Value.renderWith : (Decimal → String) → Value → String := sorry

def Value.reader : Nat → ByteReader.{0} ReadError Value := sorry

def ByteReader.lines {ε : Type} {β : Type w} : ByteReader.{u} ε β → FramedReader.{u} (FrameError ε) β := sorry

def ByteReader.seq {ε : Type} {β : Type w} : ByteReader.{u} ε β → FramedReader.{u} (FrameError ε) β := sorry

theorem render_eq (v : Value) : v.render = write v := by
  sorry

theorem renderWith_eq (number : Decimal → String) (v : Value) : v.renderWith number = writeWith number v := by
  sorry

theorem reader_run (maxDepth : Nat) (b : ByteArray) : (Value.reader maxDepth).run b = readSpec maxDepth b := by
  sorry

theorem read_begins (maxDepth : Nat) (p : ByteArray) :
    (∃ s, p.data.toList.foldlM (Value.reader maxDepth).step (Value.reader maxDepth).start = .ok s) ↔
      Begins maxDepth p := by
  sorry

theorem lines_stream {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (b : ByteArray) :
    r.lines.run b = readEachLine r.run b := by
  sorry

theorem lines_reset {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (p : List UInt8) :
    (FramedReader.outputs r.lines.step r.lines.start (p ++ [10])).1 = r.lines.start := by
  sorry

theorem seq_stream {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (b : ByteArray) :
    r.seq.run b = readEachElement r.run b := by
  sorry

theorem seq_reset {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (p : List UInt8) :
    (FramedReader.outputs r.seq.step r.seq.start (p ++ [30])).1 =
      (FramedReader.outputs r.seq.step r.seq.start [30]).1 := by
  sorry

theorem render_eq_rejects_null : kill render_eq (Value.render := fun _ => "null") := by
  intro h
  have := h (.boolean true)
  simp [writeWith] at this

theorem renderWith_eq_rejects_canonical : kill renderWith_eq (Value.renderWith := fun _ => write) := by
  intro h
  have := (h (fun _ => "0") (.decimal ⟨0, 0, by decide⟩)).symm.trans (h (fun _ => "1") (.decimal ⟨0, 0, by decide⟩))
  simp [writeWith] at this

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

namespace ExactJSON.YAML

def read : Nat → ByteArray → Except ReadError Value := sorry

theorem read_text (maxDepth : Nat) (b : ByteArray) (v : Value) :
    read maxDepth b = .ok v ↔ Holds b v ∧ v.depth ≤ maxDepth := by
  sorry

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

namespace ExactJSON.TOML

def read : Nat → ByteArray → Except ReadError Value := sorry

theorem read_text (maxDepth : Nat) (b : ByteArray) (v : Value) :
    read maxDepth b = .ok v ↔ Holds b v ∧ v.depth ≤ maxDepth := by
  sorry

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

namespace ExactJSON.RPC

def serveLines {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (maxDepth : Nat) : LineServer m := sorry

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

namespace ExactJSON.CLI

def normalizer : FramedReader.{0} (FrameError ReadError) String := sorry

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

namespace ExactJSON

def Pointer.parse? : String → Option Pointer := sorry

instance instFromValueOperation : FromValue Operation := sorry

def Value.diff : Value → Value → Array Operation := sorry

theorem pointer_parse (s : String) (p : Pointer) : Pointer.parse? s = some p ↔ p.text = s := by
  sorry

theorem lawful_operation :
    (∀ (a : Operation) (w : Value), fromValue? w = .ok a ↔ FromValue.view (α := Operation) w = toValue a) ∧
      (∀ a : Operation, FromValue.view (α := Operation) (toValue a) = toValue a) ∧
      (∀ w : Value, (FromValue.view (α := Operation) w).Part w) ∧
      (∀ (b : Operation) (w : Value),
          (toValue b).Part w ↔ (toValue b).Part (FromValue.view (α := Operation) w)) := by
  sorry

theorem view_operation (w : Value) : FromValue.view (α := Operation) w = Operation.view w := by
  sorry

theorem diff_patch (a b : Value) : a.patch (a.diff b) = some b := by
  sorry

theorem diff_self (a : Value) : a.diff a = #[] := by
  sorry

theorem diff_eq (a b : Value) : a.diff b = a.diffSpec b := by
  sorry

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
