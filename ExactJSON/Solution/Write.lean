module

public import ExactJSON.Solution.Render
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

variable {number : Decimal → String}

mutual

theorem renderToWith_toList (out : String) : (v : Value) →
    (renderToWith number out v).toList = out.toList ++ (writeWith number v).toList
  | .null => by simp [renderToWith, writeWith, String.toList_append]
  | .string s => by simp [renderToWith, writeWith, pushString_toList]
  | .integer n => by simp [renderToWith, writeWith, String.toList_append, intText_eq]
  | .decimal d => by simp [renderToWith, writeWith, String.toList_append]
  | .boolean b => by cases b <;> simp [renderToWith, writeWith, String.toList_append]
  | .array ⟨items⟩ => by
    have h := renderItemsWith_toList (out.push '[') items
    simp only [renderToWith, writeWith, String.toList_push, String.toList_append]
    rw [h]
    simp [String.toList_push]
  | .table members => by
    have h := renderMembersWith_toList (out.push '{') members
    simp only [renderToWith, writeWith, String.toList_push, String.toList_append]
    rw [h]
    simp [String.toList_push]

private theorem renderItemsWith_toList (out : String) : (items : List Value) →
    (renderItemsWith number out items).toList = out.toList ++ (writeItemsWith number items).toList
  | [] => by simp [renderItemsWith, writeItemsWith]
  | [v] => by
    simp only [renderItemsWith, writeItemsWith]
    exact renderToWith_toList out v
  | v :: w :: rest => by
    have h1 := renderItemsWith_toList ((renderToWith number out v).push ',') (w :: rest)
    have h2 := renderToWith_toList out v
    simp only [renderItemsWith, writeItemsWith, String.toList_append]
    rw [h1]
    simp only [String.toList_push, h2]
    simp

private theorem renderMembersWith_toList {lo : Option String} (out : String) : (members : Members lo) →
    (renderMembersWith number out members).toList = out.toList ++ (writeMembersWith number members).toList
  | .nil => by simp [renderMembersWith, writeMembersWith]
  | .cons k _ v .nil => by
    have h := renderToWith_toList ((pushString out k).push ':') v
    simp only [renderMembersWith, writeMembersWith, String.toList_append]
    rw [h]
    simp [String.toList_push, pushString_toList]
  | .cons k _ v (.cons k' h' v' rest) => by
    have h1 := renderMembersWith_toList ((renderToWith number ((pushString out k).push ':') v).push ',')
      (.cons k' h' v' rest)
    have h2 := renderToWith_toList ((pushString out k).push ':') v
    simp only [renderMembersWith, writeMembersWith, String.toList_append]
    rw [h1]
    simp only [String.toList_push, h2, pushString_toList]
    simp

end

theorem renderWith_eq_writeWith (number : Decimal → String) (v : Value) : renderWith number v = writeWith number v :=
  String.toList_inj.mp (by simp [renderWith, renderToWith_toList])

theorem render_eq_write (v : Value) : render v = write v :=
  (renderWith_eq_writeWith decimalText v).trans (congrArg (writeWith · v) (funext decimalText_eq))

mutual

private theorem depth_le_write : ∀ v : Value, v.depth ≤ (writeWith number v).length
  | .null | .boolean _ | .integer _ | .decimal _ | .string _ => Nat.zero_le _
  | .array ⟨items⟩ => by
    have := itemsDepth_le_writeItems items
    have h : ("[" : String).length = 1 := by decide
    simp only [Value.depth, writeWith, String.length_append]
    omega
  | .table ms => by
    have := membersDepth_le_writeMembers ms
    have h : ("{" : String).length = 1 := by decide
    simp only [Value.depth, writeWith, String.length_append]
    omega

private theorem itemsDepth_le_writeItems : ∀ items : List Value,
    itemsDepth items ≤ (writeItemsWith number items).length
  | [] => Nat.zero_le _
  | [v] => by
    have := depth_le_write v
    simp only [itemsDepth, writeItemsWith]
    omega
  | v :: w :: vs => by
    have h1 := depth_le_write v
    have h2 := itemsDepth_le_writeItems (w :: vs)
    simp only [itemsDepth, writeItemsWith, String.length_append] at *
    omega

private theorem membersDepth_le_writeMembers {lo : Option String} : ∀ ms : Members lo,
    membersDepth ms ≤ (writeMembersWith number ms).length
  | .nil => Nat.zero_le _
  | .cons k _ v .nil => by
    have := depth_le_write v
    simp only [membersDepth, writeMembersWith, String.length_append]
    omega
  | .cons k _ v (.cons k' h' v' ms) => by
    have h1 := depth_le_write v
    have h2 := membersDepth_le_writeMembers (.cons k' h' v' ms)
    simp only [membersDepth, writeMembersWith, String.length_append] at *
    omega

end

theorem depth_le_render_length (v : Value) : v.depth ≤ v.render.length := by
  rw [render_eq_write]
  exact depth_le_write v

end Value

theorem render_eq (v : Value) : v.render = write v := Value.render_eq_write v

theorem renderWith_eq (number : Decimal → String) (v : Value) : v.renderWith number = writeWith number v :=
  Value.renderWith_eq_writeWith number v

end ExactJSON
