module

public import ExactJSON.Codec
public import ExactJSON.Text
meta import ExactJSON.Kill

public section

namespace ExactJSON

universe u

private theorem foldl_renderLines (l : List Value) (out : String) :
    l.foldl (fun out v => (Value.renderTo out v).push '\n') out =
      out ++ String.join (l.map fun v => v.render ++ "\n") := by
  induction l generalizing out with
  | nil => simp
  | cons v l ih =>
    rw [List.foldl_cons, ih]
    apply String.ext
    simp [String.toList_append, String.toList_push, Value.renderTo_toList out v, Value.render]

theorem renderLines_eq (vs : Array Value) :
    Value.renderLines vs = String.join (vs.toList.map fun v => v.render ++ "\n") := by
  rw [Value.renderLines, ← Array.foldl_toList, foldl_renderLines, String.empty_append]

theorem encodeLines_eq {α : Type u} [ToValue α] (as : Array α) :
    encodeLines as = Value.renderLines (as.map toValue) := by
  rw [encodeLines, Value.renderLines, Array.foldl_map]

private theorem foldl_renderSeq (l : List Value) (out : String) :
    l.foldl (fun out v => (Value.renderTo (out.push '\x1e') v).push '\n') out =
      out ++ String.join (l.map fun v => "\x1e" ++ v.render ++ "\n") := by
  induction l generalizing out with
  | nil => simp
  | cons v l ih =>
    rw [List.foldl_cons, ih]
    apply String.ext
    simp [String.toList_append, String.toList_push, Value.renderTo_toList (out.push '\x1e') v, Value.render]

theorem renderSeq_eq (vs : Array Value) :
    Value.renderSeq vs = String.join (vs.toList.map fun v => "\x1e" ++ v.render ++ "\n") := by
  rw [Value.renderSeq, ← Array.foldl_toList, foldl_renderSeq, String.empty_append]

theorem encodeSeq_eq {α : Type u} [ToValue α] (as : Array α) : encodeSeq as = Value.renderSeq (as.map toValue) := by
  rw [encodeSeq, Value.renderSeq, Array.foldl_map]

theorem renderSeq_eq_rejects_empty : kill% renderSeq_eq (Value.renderSeq := fun _ => "") := by
  intro h
  have := congrArg String.toList (h #[.null])
  simp at this

theorem encodeSeq_eq_rejects_constant : kill% encodeSeq_eq (encodeSeq := fun _ => "x") := by
  intro h
  have := @h PUnit ⟨fun _ => .null⟩ #[]
  simp [renderSeq_eq] at this

theorem renderLines_eq_rejects_empty : kill% renderLines_eq (Value.renderLines := fun _ => "") := by
  intro h
  have := congrArg String.toList (h #[.null])
  simp at this

theorem encodeLines_eq_rejects_constant : kill% encodeLines_eq (encodeLines := fun _ => "x") := by
  intro h
  have := @h PUnit ⟨fun _ => .null⟩ #[]
  simp [renderLines_eq] at this

end ExactJSON
