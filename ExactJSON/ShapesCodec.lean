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

theorem lawful_examples : LawfulValue Example.Point ∧ LawfulValue Example.Shape ∧ LawfulValue Example.Envelope :=
  ⟨inferInstance, inferInstance, inferInstance⟩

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

theorem lawful_examples_rejects_failure :
    ¬ (@LawfulValue Example.Point Example.instToValuePoint ⟨fun _ => .error "", id⟩ ∧ LawfulValue Example.Shape ∧
      LawfulValue Example.Envelope) := by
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

end ExactJSON
