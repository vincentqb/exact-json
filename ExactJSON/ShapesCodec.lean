module

public import ExactJSON.ShapesDerived
meta import ExactJSON.Kill

public section

namespace ExactJSON

universe u

theorem codec_point (p : Example.Point) :
    toValue p = .table ((match p.label? with | none => #[] | some l => #[("label", toValue l)]) ++
      #[("x", toValue p.x), ("y", toValue p.y)]) := by
  obtain ⟨x, y, label?⟩ := p
  cases label? <;> rfl

theorem codec_shape (s : Example.Shape) :
    toValue s = (match s with
      | .dot => .table #[("dot", .table #[])]
      | .circle r => .table #[("circle", .table #[("radius", toValue r)])]
      | .rect w h => .table #[("rect", .table #[("height", toValue h), ("width", toValue w)])]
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

theorem LawfulValue.laws {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] :
    (∀ (a : α) (w : Value), fromValue? w = .ok a ↔ FromValue.view (α := α) w = toValue a) ∧
      (∀ a : α, FromValue.view (α := α) (toValue a) = toValue a) ∧
      (∀ w : Value, (FromValue.view (α := α) w).Part w) ∧
      (∀ (b : α) (w : Value), (toValue b).Part w ↔ (toValue b).Part (FromValue.view (α := α) w)) ∧
      ∀ a : α, (toValue a).isValid = true :=
  ⟨LawfulValue.fromValue_iff, LawfulValue.view_toValue, LawfulValue.view_part,
    fun b w => ⟨LawfulValue.view_max b w, fun h => h.trans (LawfulValue.view_part w)⟩, LawfulValue.toValue_valid⟩

theorem lawful_point :
    (∀ (a : Example.Point) (w : Value), fromValue? w = .ok a ↔ FromValue.view (α := Example.Point) w = toValue a) ∧
      (∀ a : Example.Point, FromValue.view (α := Example.Point) (toValue a) = toValue a) ∧
      (∀ w : Value, (FromValue.view (α := Example.Point) w).Part w) ∧
      (∀ (b : Example.Point) (w : Value),
          (toValue b).Part w ↔ (toValue b).Part (FromValue.view (α := Example.Point) w)) ∧
      ∀ a : Example.Point, (toValue a).isValid = true :=
  LawfulValue.laws

theorem lawful_shape :
    (∀ (a : Example.Shape) (w : Value), fromValue? w = .ok a ↔ FromValue.view (α := Example.Shape) w = toValue a) ∧
      (∀ a : Example.Shape, FromValue.view (α := Example.Shape) (toValue a) = toValue a) ∧
      (∀ w : Value, (FromValue.view (α := Example.Shape) w).Part w) ∧
      (∀ (b : Example.Shape) (w : Value),
          (toValue b).Part w ↔ (toValue b).Part (FromValue.view (α := Example.Shape) w)) ∧
      ∀ a : Example.Shape, (toValue a).isValid = true :=
  LawfulValue.laws

theorem lawful_envelope :
    (∀ (a : Example.Envelope) (w : Value),
        fromValue? w = .ok a ↔ FromValue.view (α := Example.Envelope) w = toValue a) ∧
      (∀ a : Example.Envelope, FromValue.view (α := Example.Envelope) (toValue a) = toValue a) ∧
      (∀ w : Value, (FromValue.view (α := Example.Envelope) w).Part w) ∧
      (∀ (b : Example.Envelope) (w : Value),
          (toValue b).Part w ↔ (toValue b).Part (FromValue.view (α := Example.Envelope) w)) ∧
      ∀ a : Example.Envelope, (toValue a).isValid = true :=
  LawfulValue.laws

theorem lawful_outline :
    (∀ (a : Example.Outline) (w : Value), fromValue? w = .ok a ↔ FromValue.view (α := Example.Outline) w = toValue a) ∧
      (∀ a : Example.Outline, FromValue.view (α := Example.Outline) (toValue a) = toValue a) ∧
      (∀ w : Value, (FromValue.view (α := Example.Outline) w).Part w) ∧
      (∀ (b : Example.Outline) (w : Value),
          (toValue b).Part w ↔ (toValue b).Part (FromValue.view (α := Example.Outline) w)) ∧
      ∀ a : Example.Outline, (toValue a).isValid = true :=
  LawfulValue.laws

theorem lawful_thread :
    (∀ (a : Example.Thread) (w : Value), fromValue? w = .ok a ↔ FromValue.view (α := Example.Thread) w = toValue a) ∧
      (∀ a : Example.Thread, FromValue.view (α := Example.Thread) (toValue a) = toValue a) ∧
      (∀ w : Value, (FromValue.view (α := Example.Thread) w).Part w) ∧
      (∀ (b : Example.Thread) (w : Value),
          (toValue b).Part w ↔ (toValue b).Part (FromValue.view (α := Example.Thread) w)) ∧
      ∀ a : Example.Thread, (toValue a).isValid = true :=
  LawfulValue.laws

theorem view_point (w : Value) :
    FromValue.view (α := Example.Point) w = Value.keepWith [("label", id), ("x", id), ("y", id)] w :=
  Derive.keepWith_agree (.cons (fun _ _ => rfl) (.cons (fun _ _ => rfl) (.cons (fun _ _ => rfl) .nil)))

theorem view_shape (w : Value) :
    FromValue.view (α := Example.Shape) w = Value.keepWith [("circle", Value.keepWith [("radius", id)]),
      ("dot", Value.keepWith []), ("rect", Value.keepWith [("height", id), ("width", id)]),
      ("scaled", Value.keepWith [("factor", id), ("inner", FromValue.view (α := Example.Shape))])] w := by
  rw [Example.exactJSON.ExactJSON.Example.Shape.view_eq]
  exact Derive.keepWith_agree
    (.cons (fun _ _ => Derive.keepWith_agree (.cons (fun _ _ => rfl) .nil))
    (.cons (fun _ _ => Derive.keepWith_agree .nil)
    (.cons (fun _ _ => Derive.keepWith_agree (.cons (fun _ _ => rfl) (.cons (fun _ _ => rfl) .nil)))
    (.cons (fun _ _ => Derive.keepWith_agree (.cons (fun _ _ => rfl) (.cons (fun _ _ => rfl) .nil))) .nil))))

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

theorem codec_point_rejects_null : kill% codec_point (Example.instToValuePoint := ⟨fun _ => .null⟩) := by
  intro h
  cases h ⟨0, 0, none⟩

theorem codec_shape_rejects_null : kill% codec_shape (Example.instToValueShape := ⟨fun _ => .null⟩) := by
  intro h
  cases h .dot

theorem codec_envelope_rejects_null : kill% codec_envelope (Example.instToValueEnvelope := ⟨fun _ => .null⟩) := by
  intro h
  cases h ⟨0, none, .dot⟩

theorem codec_outline_rejects_null : kill% codec_outline (Example.instToValueOutline := ⟨fun _ => .null⟩) := by
  intro h
  cases h (.item "")

theorem codec_thread_rejects_null : kill% codec_thread (Example.instToValueThread := ⟨fun _ => .null⟩) := by
  intro h
  cases h ⟨"", none⟩

theorem lawful_point_rejects_failure : kill% lawful_point (Example.instFromValuePoint := ⟨fun _ => .error "", id⟩) := by
  intro ⟨h, _⟩
  cases (h ⟨0, 0, none⟩ (toValue (⟨0, 0, none⟩ : Example.Point))).mpr rfl

theorem lawful_shape_rejects_failure : kill% lawful_shape (Example.instFromValueShape := ⟨fun _ => .error "", id⟩) := by
  intro ⟨h, _⟩
  cases (h .dot (toValue (.dot : Example.Shape))).mpr rfl

theorem lawful_envelope_rejects_failure :
    kill% lawful_envelope (Example.instFromValueEnvelope := ⟨fun _ => .error "", id⟩) := by
  intro ⟨h, _⟩
  cases (h ⟨0, none, .dot⟩ (toValue (⟨0, none, .dot⟩ : Example.Envelope))).mpr rfl

theorem lawful_outline_rejects_failure :
    kill% lawful_outline (Example.instFromValueOutline := ⟨fun _ => .error "", id⟩) := by
  intro ⟨h, _⟩
  cases (h (.item "") (toValue (.item "" : Example.Outline))).mpr rfl

theorem lawful_thread_rejects_failure :
    kill% lawful_thread (Example.instFromValueThread := ⟨fun _ => .error "", id⟩) := by
  intro ⟨h, _⟩
  cases (h ⟨"", none⟩ (toValue (⟨"", none⟩ : Example.Thread))).mpr rfl

theorem view_point_rejects_strict : kill% view_point (Example.instFromValuePoint := ⟨fun _ => .error "", id⟩) := by
  intro h
  exact absurd (h (.table #[("z", .null)])) (by decide)

theorem view_point_rejects_dropped :
    kill% view_point (Example.instFromValuePoint := ⟨fun _ => .error "", Value.keepWith [("x", id), ("y", id)]⟩) := by
  intro h
  exact absurd (h (.table #[("label", .null)])) (by decide)

theorem view_shape_rejects_strict : kill% view_shape (Example.instFromValueShape := ⟨fun _ => .error "", id⟩) := by
  intro h
  exact absurd (h (.table #[("z", .null)])) (by decide)

theorem view_shape_rejects_dropped :
    kill% view_shape (Example.instFromValueShape := ⟨fun _ => .error "", Value.keepWith [("circle", id)]⟩) := by
  intro h
  exact absurd (h (.table #[("dot", .null)])) (by decide)

theorem view_shape_rejects_unfiltered :
    kill% view_shape (Example.instFromValueShape := ⟨fun _ => .error "", Value.keepWith [("circle",
      Value.keepWith [("radius", id)]), ("dot", id), ("rect", Value.keepWith [("height", id), ("width", id)]),
      ("scaled", Value.keepWith [("factor", id), ("inner", id)])]⟩) := by
  intro h
  exact absurd (h (.table #[("dot", .table #[("z", .null)])])) (by decide)

theorem view_envelope_rejects_strict :
    kill% view_envelope (Example.instFromValueEnvelope := ⟨fun _ => .error "", id⟩) := by
  intro h
  exact absurd (h (.table #[("z", .null)])) (by decide)

theorem view_envelope_rejects_dropped :
    kill% view_envelope (Example.instFromValueEnvelope :=
      ⟨fun _ => .error "", Value.keepWith [("id", id), ("shape", FromValue.view (α := Example.Shape))]⟩) := by
  intro h
  exact absurd (h (.table #[("note", .null)])) (by decide)

theorem view_outline_rejects_strict :
    kill% view_outline (Example.instFromValueOutline := ⟨fun _ => .error "", id⟩) := by
  intro h
  exact absurd (h (.table #[("z", .null)])) (by decide)

theorem view_outline_rejects_dropped :
    kill% view_outline (Example.instFromValueOutline := ⟨fun _ => .error "", Value.keepWith [("item", id)]⟩) := by
  intro h
  exact absurd (h (.table #[("part", .null)])) (by decide)

theorem view_thread_rejects_strict : kill% view_thread (Example.instFromValueThread := ⟨fun _ => .error "", id⟩) := by
  intro h
  exact absurd (h (.table #[("z", .null)])) (by decide)

theorem view_thread_rejects_dropped :
    kill% view_thread (Example.instFromValueThread := ⟨fun _ => .error "", Value.keepWith [("text", id)]⟩) := by
  intro h
  exact absurd (h (.table #[("reply", .null)])) (by decide)

end ExactJSON
