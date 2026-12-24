module

public import ExactJSON.Canonical

@[expose] public section

namespace ExactJSON

def escapeList (cs : List Char) : List Char := cs.flatMap fun c => (escapeChar c).toList

theorem escapeList_nil : escapeList [] = [] := by simp [escapeList]

theorem escapeList_cons (c : Char) (cs : List Char) :
    escapeList (c :: cs) = (escapeChar c).toList ++ escapeList cs := by
  simp [escapeList]

theorem stringText_toList (s : String) : (stringText s).toList = '"' :: (escapeList s.toList ++ ['"']) := by
  simp [stringText, String.toList_append, escapeList, List.flatMap_map]

namespace Value

def itemsText (number : Decimal → String) (items : List Value) : List Char := (writeItemsWith number items).toList

def memberText (number : Decimal → String) (key : String) (v : Value) : List Char :=
  '"' :: (escapeList key.toList ++ '"' :: ':' :: (writeWith number v).toList)

def membersText (number : Decimal → String) : List (String × Value) → List Char
  | [] => []
  | [(k, v)] => memberText number k v
  | (k, v) :: rest => memberText number k v ++ ',' :: membersText number rest

variable {number : Decimal → String}

theorem membersText_singleton (key : String) (v : Value) : membersText number [(key, v)] = memberText number key v :=
  rfl

theorem membersText_cons (key : String) (v : Value) (m : String × Value) (rest : List (String × Value)) :
    membersText number ((key, v) :: m :: rest) = memberText number key v ++ ',' :: membersText number (m :: rest) :=
  rfl

private theorem writeMembers_text {lo : Option String} : (members : Members lo) →
    (writeMembersWith number members).toList = membersText number members.toList
  | .nil => by simp [writeMembersWith, membersText, Members.toList]
  | .cons k _ v .nil => by
    rw [Members.toList, Members.toList, membersText_singleton]
    simp [memberText, writeMembersWith, String.toList_append, stringText_toList]
  | .cons k _ v (.cons k' h' v' rest) => by
    have ih := writeMembers_text (.cons k' h' v' rest)
    simp only [Members.toList] at ih ⊢
    rw [membersText_cons, ← ih]
    simp [memberText, writeMembersWith, String.toList_append, stringText_toList]

theorem text_null : (writeWith number .null).toList = ['n', 'u', 'l', 'l'] := by
  simp only [writeWith]
  decide

theorem text_boolean (b : Bool) :
    (writeWith number (.boolean b)).toList = if b then ['t', 'r', 'u', 'e'] else ['f', 'a', 'l', 's', 'e'] := by
  cases b <;> simp only [writeWith] <;> decide

theorem text_integer (n : Int) : (writeWith number (.integer n)).toList = (toString n).toList := by
  simp only [writeWith]

theorem text_decimal (d : Decimal) : (writeWith number (.decimal d)).toList = (number d).toList := by
  simp only [writeWith]

theorem text_string (s : String) : (writeWith number (.string s)).toList = '"' :: (escapeList s.toList ++ ['"']) := by
  simp only [writeWith]
  exact stringText_toList s

theorem text_array (items : List Value) :
    (writeWith number (.array ⟨items⟩)).toList = '[' :: (itemsText number items ++ [']']) := by
  simp [writeWith, itemsText, String.toList_append]

theorem text_table (members : Members none) :
    (writeWith number (.table members)).toList = '{' :: (membersText number members.toList ++ ['}']) := by
  simp [writeWith, writeMembers_text, String.toList_append]

theorem itemsText_nil : itemsText number [] = [] := by
  simp [itemsText, writeItemsWith]

theorem itemsText_singleton (v : Value) : itemsText number [v] = (writeWith number v).toList := by
  simp [itemsText, writeItemsWith]

theorem itemsText_cons (v w : Value) (rest : List Value) :
    itemsText number (v :: w :: rest) = (writeWith number v).toList ++ ',' :: itemsText number (w :: rest) := by
  simp [itemsText, writeItemsWith, String.toList_append]

end Value

end ExactJSON
