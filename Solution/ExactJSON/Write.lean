module

public import Solution.ExactJSON.Render
public import ExactJSON.Text

@[expose] public section

namespace ExactJSON

private theorem pushChar_escapeChar (c : Char) : (pushChar "" c).toList = (escapeChar c).toList := by
  by_cases h1 : c = '"'
  · subst h1; simp [pushChar, escapeChar]
  by_cases h2 : c = '\\'
  · subst h2; simp [pushChar, escapeChar]
  by_cases h3 : mustEscape c = true
  · simp only [pushChar, escapeChar, beq_iff_eq, h1, h2, h3, Bool.not_true, Bool.false_eq_true, ite_false,
      ite_true]
    by_cases b : c = '\x08'
    · simp [b]
    by_cases t : c = '\t'
    · simp [t]
    by_cases nl : c = '\n'
    · simp [nl]
    by_cases f : c = '\x0c'
    · simp [f]
    by_cases r : c = '\r'
    · simp [r]
    simp only [b, t, nl, f, r, ite_false, String.toList_push, String.toList_append]
    simp [hexChar, hexChar]
  · have hb : c ≠ '\x08' ∧ c ≠ '\t' ∧ c ≠ '\n' ∧ c ≠ '\x0c' ∧ c ≠ '\r' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp [mustEscape] at h3)
    simp only [Bool.not_eq_true] at h3
    simp only [pushChar, escapeChar, beq_iff_eq, h1, h2, h3, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
      Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    simp

private theorem pushChar_toList (out : String) (c : Char) :
    (pushChar out c).toList = out.toList ++ (escapeChar c).toList := by
  rw [← pushChar_escapeChar]
  simp only [pushChar]
  repeat' split
  all_goals simp_all [String.toList_append, String.toList_push]

private theorem foldl_pushChar_toList : ∀ (cs : List Char) (out : String),
    (cs.foldl pushChar out).toList = out.toList ++ escapeList cs
  | [], _ => by simp [escapeList]
  | c :: cs, out => by
    rw [List.foldl_cons, foldl_pushChar_toList cs, pushChar_toList, escapeList_cons, List.append_assoc]

private theorem pushString_toList (out s : String) :
    (pushString out s).toList = out.toList ++ (stringText s).toList := by
  simp [pushString, String.foldl_eq_foldl_toList, String.toList_push, foldl_pushChar_toList, stringText_toList]

namespace Value

mutual

/-- The renderer writes after `out` the canonical text of a value. -/
theorem renderTo_toList (out : String) : (v : Value) →
    (renderTo out v).toList = out.toList ++ (write v).toList
  | .null => by simp [renderTo, write, String.toList_append]
  | .string s => by simp [renderTo, write, pushString_toList]
  | .integer n => by simp [renderTo, write, String.toList_append, intText_eq]
  | .decimal d => by simp [renderTo, write, String.toList_append]
  | .boolean b => by cases b <;> simp [renderTo, write, String.toList_append]
  | .array ⟨items⟩ => by
    have h := renderItems_toList (out.push '[') items
    simp only [renderTo, write, String.toList_push, String.toList_append]
    rw [h]
    simp [String.toList_push]
  | .table members => by
    have h := renderMembers_toList (out.push '{') members
    simp only [renderTo, write, String.toList_push, String.toList_append]
    rw [h]
    simp [String.toList_push]

private theorem renderItems_toList (out : String) : (items : List Value) →
    (renderItems out items).toList = out.toList ++ (writeItems items).toList
  | [] => by simp [renderItems, writeItems]
  | [v] => by
    simp only [renderItems, writeItems]
    exact renderTo_toList out v
  | v :: w :: rest => by
    have h1 := renderItems_toList ((renderTo out v).push ',') (w :: rest)
    have h2 := renderTo_toList out v
    simp only [renderItems, writeItems, String.toList_append]
    rw [h1]
    simp only [String.toList_push, h2]
    simp

private theorem renderMembers_toList {lo : Option String} (out : String) : (members : Members lo) →
    (renderMembers out members).toList = out.toList ++ (writeMembers members).toList
  | .nil => by simp [renderMembers, writeMembers]
  | .cons k _ v .nil => by
    have h := renderTo_toList ((pushString out k).push ':') v
    simp only [renderMembers, writeMembers, String.toList_append]
    rw [h]
    simp [String.toList_push, pushString_toList]
  | .cons k _ v (.cons k' h' v' rest) => by
    have h1 := renderMembers_toList ((renderTo ((pushString out k).push ':') v).push ',') (.cons k' h' v' rest)
    have h2 := renderTo_toList ((pushString out k).push ':') v
    simp only [renderMembers, writeMembers, String.toList_append]
    rw [h1]
    simp only [String.toList_push, h2, pushString_toList]
    simp

end

theorem render_eq_write (v : Value) : render v = write v :=
  String.toList_inj.mp (by simp [render, renderTo_toList])

mutual

private theorem depth_le_write : ∀ v : Value, v.depth ≤ (write v).length
  | .null | .boolean _ | .integer _ | .decimal _ | .string _ => Nat.zero_le _
  | .array ⟨items⟩ => by
    have := itemsDepth_le_writeItems items
    have h : ("[" : String).length = 1 := by decide
    simp only [Value.depth, write, String.length_append]
    omega
  | .table ms => by
    have := membersDepth_le_writeMembers ms
    have h : ("{" : String).length = 1 := by decide
    simp only [Value.depth, write, String.length_append]
    omega

private theorem itemsDepth_le_writeItems : ∀ items : List Value, itemsDepth items ≤ (writeItems items).length
  | [] => Nat.zero_le _
  | [v] => by
    have := depth_le_write v
    simp only [itemsDepth, writeItems]
    omega
  | v :: w :: vs => by
    have h1 := depth_le_write v
    have h2 := itemsDepth_le_writeItems (w :: vs)
    simp only [itemsDepth, writeItems, String.length_append] at *
    omega

private theorem membersDepth_le_writeMembers {lo : Option String} : ∀ ms : Members lo,
    membersDepth ms ≤ (writeMembers ms).length
  | .nil => Nat.zero_le _
  | .cons k _ v .nil => by
    have := depth_le_write v
    simp only [membersDepth, writeMembers, String.length_append]
    omega
  | .cons k _ v (.cons k' h' v' ms) => by
    have h1 := depth_le_write v
    have h2 := membersDepth_le_writeMembers (.cons k' h' v' ms)
    simp only [membersDepth, writeMembers, String.length_append] at *
    omega

end

theorem depth_le_render_length (v : Value) : v.depth ≤ v.render.length := by
  rw [render_eq_write]
  exact depth_le_write v

end Value

/-- `render` writes the canonical text that `write` spells out. -/
theorem render_eq (v : Value) : v.render = write v := Value.render_eq_write v

end ExactJSON
