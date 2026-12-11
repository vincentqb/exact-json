module

public import ExactJSON.Canonical

@[expose] public section

namespace ExactJSON

/-- The characters that `escapeChar` writes for the characters `cs`, one after another. -/
def escapeList (cs : List Char) : List Char := cs.flatMap fun c => (escapeChar c).toList

theorem escapeList_nil : escapeList [] = [] := by simp [escapeList]

theorem escapeList_cons (c : Char) (cs : List Char) :
    escapeList (c :: cs) = (escapeChar c).toList ++ escapeList cs := by
  simp [escapeList]

theorem stringText_toList (s : String) : (stringText s).toList = '"' :: (escapeList s.toList ++ ['"']) := by
  simp [stringText, String.toList_append, escapeList, List.flatMap_map]

namespace Value

def itemsText (items : List Value) : List Char := (writeItems items).toList

def memberText (key : String) (v : Value) : List Char :=
  '"' :: (escapeList key.toList ++ '"' :: ':' :: (write v).toList)

/-- The text of a table's members, each key's text, a colon and its value's text, with commas between them. -/
def membersText : List (String × Value) → List Char
  | [] => []
  | [(k, v)] => memberText k v
  | (k, v) :: rest => memberText k v ++ ',' :: membersText rest

theorem membersText_singleton (key : String) (v : Value) : membersText [(key, v)] = memberText key v := rfl

theorem membersText_cons (key : String) (v : Value) (m : String × Value) (rest : List (String × Value)) :
    membersText ((key, v) :: m :: rest) = memberText key v ++ ',' :: membersText (m :: rest) := rfl

private theorem writeMembers_text {lo : Option String} : (members : Members lo) →
    (writeMembers members).toList = membersText members.toList
  | .nil => by simp [writeMembers, membersText, Members.toList]
  | .cons k _ v .nil => by
    rw [Members.toList, Members.toList, membersText_singleton]
    simp [memberText, writeMembers, String.toList_append, stringText_toList]
  | .cons k _ v (.cons k' h' v' rest) => by
    have ih := writeMembers_text (.cons k' h' v' rest)
    simp only [Members.toList] at ih ⊢
    rw [membersText_cons, ← ih]
    simp [memberText, writeMembers, String.toList_append, stringText_toList]

theorem text_null : (write .null).toList = ['n', 'u', 'l', 'l'] := by decide

theorem text_boolean (b : Bool) :
    (write (.boolean b)).toList = if b then ['t', 'r', 'u', 'e'] else ['f', 'a', 'l', 's', 'e'] := by
  cases b <;> decide

theorem text_string (s : String) : (write (.string s)).toList = '"' :: (escapeList s.toList ++ ['"']) := by
  simp only [write]
  exact stringText_toList s

theorem text_array (items : List Value) :
    (write (.array ⟨items⟩)).toList = '[' :: (itemsText items ++ [']']) := by
  simp [write, itemsText, String.toList_append]

theorem text_table (members : Members none) :
    (write (.table members)).toList = '{' :: (membersText members.toList ++ ['}']) := by
  simp [write, writeMembers_text, String.toList_append]

theorem itemsText_singleton (v : Value) : itemsText [v] = (write v).toList := by
  simp [itemsText, writeItems]

theorem itemsText_cons (v w : Value) (rest : List Value) :
    itemsText (v :: w :: rest) = (write v).toList ++ ',' :: itemsText (w :: rest) := by
  simp [itemsText, writeItems, String.toList_append]

end Value

end ExactJSON
