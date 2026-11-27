module

public import ExactJSON.ShapesDerived

public section

namespace ExactJSON

theorem codec_point (p : Example.Point) :
    toValue p = .table ((match p.label? with | none => #[] | some l => #[("label", toValue l)]) ++
      #[("x", toValue p.x), ("y", toValue p.y)]) := by
  obtain ⟨x, y, label?⟩ := p
  cases label? <;> rfl

theorem codec_shape (s : Example.Shape) :
    toValue s = (match s with
      | .dot => .string "dot"
      | .circle r => .table #[("circle", .table #[("radius", toValue r)])]
      | .rect w h => .table #[("rect", .table #[("height", toValue h), ("width", toValue w)])]
      | .tagged n => .table #[("tagged", toValue n)]
      | .pair n t => .table #[("pair", .array #[toValue n, toValue t])]
      | .scaled f inner => .table #[("scaled", .table #[("factor", toValue f), ("inner", toValue inner)])]) := by
  cases s <;> rfl

theorem codec_envelope (e : Example.Envelope) :
    toValue e = .table (#[("id", toValue e.id)] ++
      (match e.note? with | none => #[] | some none => #[("note", .null)] | some (some n) => #[("note", toValue n)]) ++
      #[("shape", toValue e.shape)]) := by
  obtain ⟨id, note?, shape⟩ := e
  rcases note? with _ | _ | n <;> rfl

theorem codec_outline (o : Example.Outline) :
    toValue o = (match o with
      | .item t => .table #[("item", .table #[("title", toValue t)])]
      | .part t cs => .table #[("part", .table #[("children", toValue cs), ("title", toValue t)])]) := by
  cases o with
  | item t => exact Example.exactJSON.ExactJSON.Example.Outline.toValue_item t
  | part t cs => exact Example.exactJSON.ExactJSON.Example.Outline.toValue_part t cs

theorem codec_thread (t : Example.Thread) :
    toValue t = .table ((match t.reply? with | none => #[] | some r => #[("reply", toValue r)]) ++
      #[("text", toValue t.text)]) := by
  obtain ⟨text, reply?⟩ := t
  refine (Example.exactJSON.ExactJSON.Example.Thread.toValue_mk text reply?).trans ?_
  cases reply? <;> rfl

theorem lawful_examples : LawfulValue Example.Point ∧ LawfulValue Example.Shape ∧ LawfulValue Example.Envelope ∧
    LawfulValue Example.Outline ∧ LawfulValue Example.Thread :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem view_point (w : Value) :
    FromValue.view (α := Example.Point) w = Value.keepWith [("label", id), ("x", id), ("y", id)] w :=
  Derive.keepWith_agree (.cons (fun _ _ => rfl) (.cons (fun _ _ => rfl) (.cons (fun _ _ => rfl) .nil)))

theorem view_shape (w : Value) :
    FromValue.view (α := Example.Shape) w = Value.keepWith [("circle", Value.keepWith [("radius", id)]), ("dot", id),
      ("pair", id), ("rect", Value.keepWith [("height", id), ("width", id)]),
      ("scaled", Value.keepWith [("factor", id), ("inner", FromValue.view (α := Example.Shape))]), ("tagged", id)] w := by
  rw [Example.exactJSON.ExactJSON.Example.Shape.view_eq]
  exact Derive.keepWith_agree
    (.cons (fun _ _ => Derive.keepWith_agree (.cons (fun _ _ => rfl) .nil))
    (.cons (fun _ _ => rfl)
    (.cons (fun u _ => by rcases u with _ | _ | _ | _ | _ | ⟨⟨_ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ | _ <;> rfl)
    (.cons (fun _ _ => Derive.keepWith_agree (.cons (fun _ _ => rfl) (.cons (fun _ _ => rfl) .nil)))
    (.cons (fun _ _ => Derive.keepWith_agree (.cons (fun _ _ => rfl) (.cons (fun _ _ => rfl) .nil)))
    (.cons (fun _ _ => rfl) .nil))))))

theorem view_envelope (w : Value) :
    FromValue.view (α := Example.Envelope) w =
      Value.keepWith [("id", id), ("note", id), ("shape", FromValue.view (α := Example.Shape))] w :=
  Derive.keepWith_agree (.cons (fun _ _ => rfl) (.cons (fun u _ => by cases u <;> rfl) (.cons (fun _ _ => rfl) .nil)))

theorem view_outline (w : Value) :
    FromValue.view (α := Example.Outline) w = Value.keepWith [("item", Value.keepWith [("title", id)]),
      ("part", Value.keepWith [("children", FromValue.view (α := Array Example.Outline)), ("title", id)])] w := by
  rw [Example.exactJSON.ExactJSON.Example.Outline.view_eq]
  exact Derive.keepWith_agree
    (.cons (fun _ _ => Derive.keepWith_agree (.cons (fun _ _ => rfl) .nil))
    (.cons (fun _ _ => Derive.keepWith_agree (.cons (fun u _ => by cases u <;> rfl) (.cons (fun _ _ => rfl) .nil))) .nil))

theorem view_thread (w : Value) :
    FromValue.view (α := Example.Thread) w =
      Value.keepWith [("reply", FromValue.view (α := Example.Thread)), ("text", id)] w := by
  rw [Example.exactJSON.ExactJSON.Example.Thread.view_eq]
  exact Derive.keepWith_agree (.cons (fun _ _ => rfl) (.cons (fun _ _ => rfl) .nil))

theorem codec_point_rejects_null :
    ¬ ∀ (p : Example.Point),
      @toValue Example.Point ⟨fun _ => .null⟩ p = .table ((match p.label? with | none => #[] | some l => #[("label", toValue l)]) ++
        #[("x", toValue p.x), ("y", toValue p.y)]) := by
  intro h
  cases h ⟨0, 0, none⟩

theorem codec_shape_rejects_null :
    ¬ ∀ (s : Example.Shape),
      @toValue Example.Shape ⟨fun _ => .null⟩ s = (match s with
        | .dot => .string "dot"
        | .circle r => .table #[("circle", .table #[("radius", toValue r)])]
        | .rect w h => .table #[("rect", .table #[("height", toValue h), ("width", toValue w)])]
        | .tagged n => .table #[("tagged", toValue n)]
        | .pair n t => .table #[("pair", .array #[toValue n, toValue t])]
        | .scaled f inner =>
          .table #[("scaled", .table #[("factor", toValue f), ("inner", @toValue Example.Shape ⟨fun _ => .null⟩ inner)])]) := by
  intro h
  cases h .dot

theorem codec_envelope_rejects_null :
    ¬ ∀ (e : Example.Envelope),
      @toValue Example.Envelope ⟨fun _ => .null⟩ e = .table (#[("id", toValue e.id)] ++
        (match e.note? with | none => #[] | some none => #[("note", .null)] | some (some n) => #[("note", toValue n)]) ++
        #[("shape", toValue e.shape)]) := by
  intro h
  cases h ⟨0, none, .dot⟩

theorem codec_outline_rejects_null :
    ¬ ∀ (o : Example.Outline),
      @toValue Example.Outline ⟨fun _ => .null⟩ o = (match o with
        | .item t => .table #[("item", .table #[("title", toValue t)])]
        | .part t cs => .table #[("part", .table #[("children",
            @toValue (Array Example.Outline) (@instToValueArray Example.Outline ⟨fun _ => .null⟩) cs),
            ("title", toValue t)])]) := by
  intro h
  cases h (.item "")

theorem codec_thread_rejects_null :
    ¬ ∀ (t : Example.Thread),
      @toValue Example.Thread ⟨fun _ => .null⟩ t = .table ((match t.reply? with
        | none => #[]
        | some r => #[("reply", @toValue Example.Thread ⟨fun _ => .null⟩ r)]) ++ #[("text", toValue t.text)]) := by
  intro h
  cases h ⟨"", none⟩

theorem lawful_examples_rejects_failure :
    ¬ (@LawfulValue Example.Point Example.instToValuePoint ⟨fun _ => .error "", id⟩ ∧ LawfulValue Example.Shape ∧
      LawfulValue Example.Envelope ∧ LawfulValue Example.Outline ∧ LawfulValue Example.Thread) := by
  intro ⟨h, _, _⟩
  cases (@LawfulValue.fromValue_toValue Example.Point Example.instToValuePoint ⟨fun _ => .error "", id⟩ h ⟨0, 0, none⟩)

theorem view_point_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Point ⟨fun _ => .error "", id⟩ w =
      Value.keepWith [("label", id), ("x", id), ("y", id)] w := by
  intro h
  exact absurd (h (.table #[("z", .null)])) (by decide)

theorem view_point_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Point ⟨fun _ => .error "", Value.keepWith [("x", id), ("y", id)]⟩ w =
      Value.keepWith [("label", id), ("x", id), ("y", id)] w := by
  intro h
  exact absurd (h (.table #[("label", .null)])) (by decide)

theorem view_shape_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Shape ⟨fun _ => .error "", id⟩ w = Value.keepWith
      [("circle", Value.keepWith [("radius", id)]), ("dot", id), ("pair", id),
        ("rect", Value.keepWith [("height", id), ("width", id)]),
        ("scaled", Value.keepWith [("factor", id), ("inner", @FromValue.view Example.Shape ⟨fun _ => .error "", id⟩)]),
        ("tagged", id)] w := by
  intro h
  exact absurd (h (.table #[("z", .null)])) (by decide)

theorem view_shape_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Shape ⟨fun _ => .error "", Value.keepWith [("circle", id)]⟩ w =
      Value.keepWith [("circle", Value.keepWith [("radius", id)]), ("dot", id), ("pair", id),
        ("rect", Value.keepWith [("height", id), ("width", id)]),
        ("scaled", Value.keepWith [("factor", id),
          ("inner", @FromValue.view Example.Shape ⟨fun _ => .error "", Value.keepWith [("circle", id)]⟩)]),
        ("tagged", id)] w := by
  intro h
  exact absurd (h (.table #[("dot", .null)])) (by decide)

theorem view_envelope_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Envelope ⟨fun _ => .error "", id⟩ w =
      Value.keepWith [("id", id), ("note", id), ("shape", FromValue.view (α := Example.Shape))] w := by
  intro h
  exact absurd (h (.table #[("z", .null)])) (by decide)

theorem view_envelope_rejects_dropped :
    ¬ ∀ (w : Value),
      @FromValue.view Example.Envelope ⟨fun _ => .error "",
          Value.keepWith [("id", id), ("shape", FromValue.view (α := Example.Shape))]⟩ w =
        Value.keepWith [("id", id), ("note", id), ("shape", FromValue.view (α := Example.Shape))] w := by
  intro h
  exact absurd (h (.table #[("note", .null)])) (by decide)

theorem view_outline_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Outline ⟨fun _ => .error "", id⟩ w =
      Value.keepWith [("item", Value.keepWith [("title", id)]),
        ("part", Value.keepWith [("children",
          @FromValue.view (Array Example.Outline) (@instFromValueArray Example.Outline ⟨fun _ => .error "", id⟩)),
          ("title", id)])] w := by
  intro h
  exact absurd (h (.table #[("z", .null)])) (by decide)

theorem view_outline_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Outline ⟨fun _ => .error "", Value.keepWith [("item", id)]⟩ w =
      Value.keepWith [("item", Value.keepWith [("title", id)]),
        ("part", Value.keepWith [("children", @FromValue.view (Array Example.Outline)
          (@instFromValueArray Example.Outline ⟨fun _ => .error "", Value.keepWith [("item", id)]⟩)),
          ("title", id)])] w := by
  intro h
  exact absurd (h (.table #[("part", .null)])) (by decide)

theorem view_thread_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Thread ⟨fun _ => .error "", id⟩ w =
      Value.keepWith [("reply", @FromValue.view Example.Thread ⟨fun _ => .error "", id⟩), ("text", id)] w := by
  intro h
  exact absurd (h (.table #[("z", .null)])) (by decide)

theorem view_thread_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Thread ⟨fun _ => .error "", Value.keepWith [("text", id)]⟩ w =
      Value.keepWith [("reply", @FromValue.view Example.Thread ⟨fun _ => .error "", Value.keepWith [("text", id)]⟩),
        ("text", id)] w := by
  intro h
  exact absurd (h (.table #[("reply", .null)])) (by decide)

theorem codec_event (e : Example.Event) :
    toValue e = (match e with
      | .opened p => .table #[("kind", .string "opened"), ("path", toValue p)]
      | .closed p c => .table #[("code", toValue c), ("kind", .string "closed"), ("path", toValue p)]
      | .ping => .table #[("kind", .string "ping")]) := by
  cases e <;> rfl

theorem codec_call (c : Example.Call) :
    toValue c = (match c with
      | .move s t => .table #[("method", .string "move"), ("params", .table #[("source", toValue s), ("target", toValue t)])]
      | .echo s => .table #[("method", .string "echo"), ("params", toValue s)]
      | .exit => .table #[("method", .string "exit")]) := by
  cases c <;> rfl

theorem codec_ref (r : Example.Ref) :
    toValue r = (match r with
      | .name s => toValue s
      | .number n => toValue n) := by
  cases r <;> rfl

theorem codec_outcome (o : Example.Outcome) :
    toValue o = (match o with
      | .ok n => .table #[("result", toValue n)]
      | .fail e => .table #[("error", toValue e)]) := by
  cases o <;> rfl

theorem lawful_styles : LawfulValue Example.Event ∧ LawfulValue Example.Call ∧ LawfulValue Example.Ref ∧
    LawfulValue Example.Outcome :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem view_event (w : Value) :
    FromValue.view (α := Example.Event) w = Value.keepTagged "kind"
      [("closed", [("code", id), ("kind", id), ("path", id)]), ("opened", [("kind", id), ("path", id)]),
        ("ping", [("kind", id)])] w :=
  rfl

theorem view_call (w : Value) :
    FromValue.view (α := Example.Call) w = Value.keepAdjacent "method" "params"
      [("echo", id), ("exit", id), ("move", Value.keepWith [("source", id), ("target", id)])] w :=
  rfl

theorem view_ref (w : Value) :
    FromValue.view (α := Example.Ref) w = Value.keepUnique [(Value.kindIs .string, id), (Value.kindIs .integer, id)] w :=
  rfl

theorem view_outcome (w : Value) :
    FromValue.view (α := Example.Outcome) w = Value.keepUnique
      [(Value.hasKey "error", Value.keepWith [("error", id)]), (Value.hasKey "result", Value.keepWith [("result", id)])] w :=
  rfl

theorem codec_event_rejects_null :
    ¬ ∀ (e : Example.Event),
      @toValue Example.Event ⟨fun _ => .null⟩ e = (match e with
        | .opened p => .table #[("kind", .string "opened"), ("path", toValue p)]
        | .closed p c => .table #[("code", toValue c), ("kind", .string "closed"), ("path", toValue p)]
        | .ping => .table #[("kind", .string "ping")]) := by
  intro h
  cases h .ping

theorem codec_call_rejects_null :
    ¬ ∀ (c : Example.Call),
      @toValue Example.Call ⟨fun _ => .null⟩ c = (match c with
        | .move s t => .table #[("method", .string "move"), ("params", .table #[("source", toValue s), ("target", toValue t)])]
        | .echo s => .table #[("method", .string "echo"), ("params", toValue s)]
        | .exit => .table #[("method", .string "exit")]) := by
  intro h
  cases h .exit

theorem codec_ref_rejects_null :
    ¬ ∀ (r : Example.Ref),
      @toValue Example.Ref ⟨fun _ => .null⟩ r = (match r with
        | .name s => toValue s
        | .number n => toValue n) := by
  intro h
  cases h (.name "")

theorem codec_outcome_rejects_null :
    ¬ ∀ (o : Example.Outcome),
      @toValue Example.Outcome ⟨fun _ => .null⟩ o = (match o with
        | .ok n => .table #[("result", toValue n)]
        | .fail e => .table #[("error", toValue e)]) := by
  intro h
  cases h (.ok 0)

theorem lawful_styles_rejects_failure :
    ¬ (@LawfulValue Example.Event Example.instToValueEvent ⟨fun _ => .error "", id⟩ ∧ LawfulValue Example.Call ∧
      LawfulValue Example.Ref ∧ LawfulValue Example.Outcome) := by
  intro ⟨h, _⟩
  cases (@LawfulValue.fromValue_toValue Example.Event Example.instToValueEvent ⟨fun _ => .error "", id⟩ h .ping)

theorem view_event_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Event ⟨fun _ => .error "", id⟩ w = Value.keepTagged "kind"
      [("closed", [("code", id), ("kind", id), ("path", id)]), ("opened", [("kind", id), ("path", id)]),
        ("ping", [("kind", id)])] w := by
  intro h
  exact absurd (h (.table #[("z", .null)])) (by decide)

theorem view_event_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Event ⟨fun _ => .error "", Value.keepTagged "kind"
        [("closed", [("code", id), ("kind", id)]), ("opened", [("kind", id), ("path", id)]), ("ping", [("kind", id)])]⟩ w =
      Value.keepTagged "kind"
        [("closed", [("code", id), ("kind", id), ("path", id)]), ("opened", [("kind", id), ("path", id)]),
          ("ping", [("kind", id)])] w := by
  intro h
  exact absurd (h (.table #[("kind", .string "closed"), ("path", .null)])) (by decide)

theorem view_call_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Call ⟨fun _ => .error "", id⟩ w = Value.keepAdjacent "method" "params"
      [("echo", id), ("exit", id), ("move", Value.keepWith [("source", id), ("target", id)])] w := by
  intro h
  exact absurd (h (.table #[("z", .null)])) (by decide)

theorem view_call_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Call ⟨fun _ => .error "", Value.keepAdjacent "method" "params"
        [("echo", id), ("exit", id), ("move", Value.keepWith [("source", id)])]⟩ w =
      Value.keepAdjacent "method" "params"
        [("echo", id), ("exit", id), ("move", Value.keepWith [("source", id), ("target", id)])] w := by
  intro h
  exact absurd (h (.table #[("method", .string "move"), ("params", .table #[("target", .null)])])) (by decide)

theorem view_ref_rejects_emptied :
    ¬ ∀ (w : Value), @FromValue.view Example.Ref ⟨fun _ => .error "", Value.keepWith []⟩ w =
      Value.keepUnique [(Value.kindIs .string, id), (Value.kindIs .integer, id)] w := by
  intro h
  exact absurd (h (.table #[("a", .null)])) (by decide)

theorem view_outcome_rejects_strict :
    ¬ ∀ (w : Value), @FromValue.view Example.Outcome ⟨fun _ => .error "", id⟩ w = Value.keepUnique
      [(Value.hasKey "error", Value.keepWith [("error", id)]), (Value.hasKey "result", Value.keepWith [("result", id)])] w := by
  intro h
  exact absurd (h (.table #[("error", .null), ("z", .null)])) (by decide)

theorem view_outcome_rejects_dropped :
    ¬ ∀ (w : Value), @FromValue.view Example.Outcome ⟨fun _ => .error "", Value.keepUnique
        [(Value.hasKey "error", Value.keepWith [("error", id)]), (Value.hasKey "result", Value.keepWith [])]⟩ w =
      Value.keepUnique
        [(Value.hasKey "error", Value.keepWith [("error", id)]), (Value.hasKey "result", Value.keepWith [("result", id)])] w := by
  intro h
  exact absurd (h (.table #[("result", .null)])) (by decide)

theorem view_outcome_rejects_first :
    ¬ ∀ (w : Value), @FromValue.view Example.Outcome ⟨fun _ => .error "", fun w =>
        match [(Value.hasKey "error", Value.keepWith [("error", id)]),
          (Value.hasKey "result", Value.keepWith [("result", id)])].find? (·.1 w) with
        | some (_, f) => f w
        | none => w⟩ w =
      Value.keepUnique
        [(Value.hasKey "error", Value.keepWith [("error", id)]), (Value.hasKey "result", Value.keepWith [("result", id)])] w := by
  intro h
  exact absurd (h (.table #[("error", .string "x"), ("result", .integer 1)])) (by decide)

end ExactJSON
