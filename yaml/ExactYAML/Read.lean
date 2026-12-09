module

public import ExactYAML.Lex
public import ExactJSON.Scanner
public import ExactJSON.Utf8

/-!
The reader of the YAML texts of `ExactYAML.Grammar`: a function for each relation, which tries the relation's
alternatives in its order and reads within a bound on the depth of the value. Each takes the input `s₀` it was
called on, and `s`, no longer, where it reads, so that what it leaves is no longer than `s₀`.
-/

@[expose] public section

namespace ExactJSON.YAML

/-- What a function leaves of its input `s₀`: a list no longer than `s₀`. -/
abbrev Rest (s₀ : List Char) : Type := {r : List Char // r.length ≤ s₀.length}

/-- The table of the members `ms`, in key order, unless a key repeats. -/
def table? (ms : List (String × Value)) : Option Value :=
  if keysIncrease ((Scan.sortMembers ms).map (·.1)) then some (.table (Scan.sortMembers ms).toArray) else none

theorem lex_left {a b i j : Nat} (h : a < b) : Prod.Lex (· < ·) (· < ·) (a, i) (b, j) := Prod.Lex.left _ _ h

theorem lex_right {a b i j : Nat} (h : a ≤ b) (hij : i < j) : Prod.Lex (· < ·) (· < ·) (a, i) (b, j) := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ hij

mutual

/-- `FlowNode n inFlow` at the head of `s`, within depth `d`: the value and the rest. -/
def flowNode (n : Int) (inFlow : Bool) (d : Nat) (s₀ s : List Char) (hs : s.length ≤ s₀.length) :
    Option (Value × Rest s₀) :=
  match s, hs with
  | '[' :: t, hs =>
    if d = 0 then none
    else
      match h : sep n t with
      | ']' :: r => some (.array #[], ⟨r, by have := sep_lt h; simp only [List.length_cons] at hs; omega⟩)
      | _ =>
        have hw : (sep n t).length < ('[' :: t).length := by
          have := sep_length n t
          simp only [List.length_cons]
          omega
        (flowEntries n (d - 1) s₀ (sep n t) (by omega) []).map fun p => (.array p.1.toArray, p.2)
  | '{' :: t, hs =>
    if d = 0 then none
    else
      match h : sep n t with
      | '}' :: r => some (.table #[], ⟨r, by have := sep_lt h; simp only [List.length_cons] at hs; omega⟩)
      | _ =>
        have hw : (sep n t).length < ('{' :: t).length := by
          have := sep_length n t
          simp only [List.length_cons]
          omega
        (flowPairs n (d - 1) s₀ (sep n t) (by omega) []).bind fun p => (table? p.1).map fun v => (v, p.2)
  | s, hs =>
    ((match hq : quotedF? s with
      | some (t, r) => some (.string (String.ofList t), ⟨r, by have := quotedF?_length hq; omega⟩)
      | none => none : Option (Value × Rest s₀))).orElse fun _ =>
    match hp : plainF? inFlow s with
    | some (t, r) => (resolveF t).map fun v => (v, ⟨r, by have := plainF?_length hp; omega⟩)
    | none => none
termination_by (s.length, 0)
decreasing_by all_goals exact lex_left hw

/-- `FlowEntries n` at the head of `s`, within depth `d`, after the entries `acc`, reversed. -/
def flowEntries (n : Int) (d : Nat) (s₀ s : List Char) (hs : s.length ≤ s₀.length) (acc : List Value) :
    Option (List Value × Rest s₀) :=
  match flowNode n true d s s (Nat.le_refl _) with
  | none => none
  | some (x, ⟨t, ht⟩) =>
    match h : sep n t with
    | ']' :: r => some ((x :: acc).reverse, ⟨r, by have := sep_lt h; omega⟩)
    | ',' :: u =>
      match h' : sep n u with
      | ']' :: r => some ((x :: acc).reverse, ⟨r, by have := sep_lt h; have := sep_lt h'; omega⟩)
      | _ =>
        have hw : (sep n u).length < s.length := by
          have := sep_lt h
          have := sep_length n u
          omega
        flowEntries n d s₀ (sep n u) (by omega) (x :: acc)
    | _ => none
termination_by (s.length, 1)
decreasing_by
  · exact lex_right (Nat.le_refl _) (by decide)
  · exact lex_left hw

/-- `FlowPairs n` at the head of `s`, within depth `d`, after the members `acc`, reversed. -/
def flowPairs (n : Int) (d : Nat) (s₀ s : List Char) (hs : s.length ≤ s₀.length) (acc : List (String × Value)) :
    Option (List (String × Value) × Rest s₀) :=
  match flowPair n d s s (Nat.le_refl _) with
  | none => none
  | some (m, ⟨t, ht⟩) =>
    match h : sep n t with
    | '}' :: r => some ((m :: acc).reverse, ⟨r, by have := sep_lt h; omega⟩)
    | ',' :: u =>
      match h' : sep n u with
      | '}' :: r => some ((m :: acc).reverse, ⟨r, by have := sep_lt h; have := sep_lt h'; omega⟩)
      | _ =>
        have hw : (sep n u).length < s.length := by
          have := sep_lt h
          have := sep_length n u
          omega
        flowPairs n d s₀ (sep n u) (by omega) (m :: acc)
    | _ => none
termination_by (s.length, 1)
decreasing_by
  · exact lex_right (Nat.le_refl _) (by decide)
  · exact lex_left hw

/-- `FlowPair n` at the head of `s`, within depth `d`: the member and the rest. -/
def flowPair (n : Int) (d : Nat) (s₀ s : List Char) (hs : s.length ≤ s₀.length) :
    Option ((String × Value) × Rest s₀) :=
  ((match hq : quotedF? s with
    | some (t, u) =>
      match h : sep n u with
      | ':' :: w =>
        have hw : (sep n w).length < s.length := by
          have := quotedF?_length hq
          have := sep_lt h
          have := sep_length n w
          omega
        (flowNode n true d s₀ (sep n w) (by omega)).map fun p => ((String.ofList t, p.1), p.2)
      | _ => none
    | none => none : Option ((String × Value) × Rest s₀))).orElse fun _ =>
  match hp : plainF? true s with
  | some (t, u) =>
    match resolveF t with
    | some (.string k) =>
      match h : sep n u with
      | ':' :: w =>
        if w.head?.any (plainSafe true) then none
        else
          match hx : separate? n w with
          | some x =>
            have hw : x.length < s.length := by
              have := plainF?_length hp
              have := sep_lt h
              have := separate?_length hx
              omega
            (flowNode n true d s₀ x (by omega)).map fun p => ((k, p.1), p.2)
          | none => none
      | _ => none
    | _ => none
  | none => none
termination_by (s.length, 0)
decreasing_by all_goals exact lex_left hw

/-- `BlockAfter n out` at the head of `s`, within depth `d`: the value and the rest. -/
def blockAfter (n : Int) (out : Bool) (d : Nat) (s₀ s : List Char) (hs : s.length ≤ s₀.length) :
    Option (Value × Rest s₀) :=
  ((if hw : s.head?.any white = true then
     ((match hd : s.dropWhile white with
       | '|' :: t =>
         match hl : literalF? n t with
         | some (text, r) => some (.string text, ⟨r, by
             have := literalF?_length hl
             have := dropWhile_length_le white s
             rw [hd, List.length_cons] at this
             omega⟩)
         | none => none
       | _ => none : Option (Value × Rest s₀))).orElse fun _ =>
     have hlt : (s.dropWhile white).length < s.length := dropWhile_white_length hw
     match flowNode (n + 1) false d s₀ (s.dropWhile white) (by omega) with
     | some (v, ⟨u, hu⟩) =>
       match hr : restOfLine? false u with
       | some w => some (v, ⟨commentLines w, by have := commentLines_length w; have := restOfLine?_length_le hr; omega⟩)
       | none => none
     | none => none
   else none : Option (Value × Rest s₀))).orElse fun _ =>
  match hr : restOfLine? false s with
  | some t =>
    have hlt : (commentLines t).length ≤ s.length := by
      have := commentLines_length t
      have := restOfLine?_length_le hr
      omega
    blockLines n out d s₀ (commentLines t) (by omega)
  | none => none
termination_by (s.length, 2)
decreasing_by all_goals first | exact lex_left hlt | exact lex_right hlt (by decide)

/-- `BlockLines n out` at the head of `s`, within depth `d`: the value and the rest. -/
def blockLines (n : Int) (out : Bool) (d : Nat) (s₀ s : List Char) (hs : s.length ≤ s₀.length) :
    Option (Value × Rest s₀) :=
  ((match hp : linePrefix? (n + 1) s with
    | some ('|' :: t) =>
      match hl : literalF? n t with
      | some (text, r) => some (.string text, ⟨r, by
          have := literalF?_length hl
          have := linePrefix?_length hp
          simp only [List.length_cons] at this
          omega⟩)
      | none => none
    | _ => none : Option (Value × Rest s₀))).orElse fun _ =>
  ((if seqStart (s.drop (indentOf s)) = true ∧ n + (if out then 0 else 1) ≤ (indentOf s : Int) ∧ d ≠ 0 then
     have hlt : (s.drop (indentOf s)).length ≤ s.length := drop_indentOf_le s
     (seqFrom (indentOf s) (d - 1) s₀ (s.drop (indentOf s)) (by omega) []).map fun p => (.array p.1.toArray, p.2)
   else none : Option (Value × Rest s₀))).orElse fun _ =>
  ((if n + 1 ≤ (indentOf s : Int) ∧ d ≠ 0 then
     have hlt : (s.drop (indentOf s)).length ≤ s.length := drop_indentOf_le s
     (mapFrom (indentOf s) (d - 1) s₀ (s.drop (indentOf s)) (by omega) []).bind fun p =>
       (table? p.1).map fun v => (v, p.2)
   else none : Option (Value × Rest s₀))).orElse fun _ =>
  ((match hp : linePrefix? (n + 1) s with
   | some t =>
     have hlt : t.length ≤ s.length := linePrefix?_length hp
     match flowNode (n + 1) false d s₀ t (by omega) with
     | some (v, ⟨u, hu⟩) =>
       match hr : restOfLine? false u with
       | some w => some (v, ⟨commentLines w, by have := commentLines_length w; have := restOfLine?_length_le hr; omega⟩)
       | none => none
     | none => none
   | none => none : Option (Value × Rest s₀))).orElse fun _ =>
  if s = [] ∨ ((indentOf s : Int) ≤ n ∧ ¬(out = true ∧ (indentOf s : Int) = n ∧ seqStart (s.drop (indentOf s)) = true))
  then some (.null, ⟨s, hs⟩) else none
termination_by (s.length, 1)
decreasing_by all_goals exact lex_right hlt (by decide)

/-- `SeqFrom k` at the head of `s`, within depth `d`, after the entries `acc`, reversed. -/
def seqFrom (k d : Nat) (s₀ s : List Char) (hs : s.length ≤ s₀.length) (acc : List Value) :
    Option (List Value × Rest s₀) :=
  match s, hs with
  | '-' :: t, hs =>
    have hlt : t.length < ('-' :: t).length := by simp
    match seqEntry k d t t (Nat.le_refl _) with
    | some (x, ⟨r, hr⟩) =>
      if indentOf r = k ∧ seqStart (r.drop k) = true then
        have hlt' : (r.drop k).length < ('-' :: t).length := by
          rw [List.length_drop]
          simp only [List.length_cons]
          omega
        seqFrom k d s₀ (r.drop k) (by omega) (x :: acc)
      else some ((x :: acc).reverse, ⟨r, by simp only [List.length_cons] at hs; omega⟩)
    | none => none
  | _, _ => none
termination_by (s.length, 0)
decreasing_by
  · exact lex_left hlt
  · exact lex_left hlt'

/-- `SeqEntry k` at the head of `s`, within depth `d`: the value and the rest. -/
def seqEntry (k d : Nat) (s₀ s : List Char) (hs : s.length ≤ s₀.length) : Option (Value × Rest s₀) :=
  ((if h : 1 ≤ indentOf s ∧ seqStart (s.drop (indentOf s)) = true ∧ d ≠ 0 then
     have hlt : (s.drop (indentOf s)).length < s.length := drop_indentOf_length h.1
     (seqFrom (k + 1 + indentOf s) (d - 1) s₀ (s.drop (indentOf s)) (by omega) []).map fun p =>
       (.array p.1.toArray, p.2)
   else none : Option (Value × Rest s₀))).orElse fun _ =>
  ((if h : 1 ≤ indentOf s ∧ d ≠ 0 then
     have hlt : (s.drop (indentOf s)).length < s.length := drop_indentOf_length h.1
     (mapFrom (k + 1 + indentOf s) (d - 1) s₀ (s.drop (indentOf s)) (by omega) []).bind fun p =>
       (table? p.1).map fun v => (v, p.2)
   else none : Option (Value × Rest s₀))).orElse fun _ =>
  blockAfter k false d s₀ s hs
termination_by (s.length, 3)
decreasing_by
  · exact lex_left hlt
  · exact lex_left hlt
  · exact lex_right (Nat.le_refl _) (by decide)

/-- `MapFrom k` at the head of `s`, within depth `d`, after the members `acc`, reversed. -/
def mapFrom (k d : Nat) (s₀ s : List Char) (hs : s.length ≤ s₀.length) (acc : List (String × Value)) :
    Option (List (String × Value) × Rest s₀) :=
  match h : mapKey? s with
  | some (key, u) =>
    have hlt : u.length < s.length := mapKey?_length h
    match blockAfter k true d u u (Nat.le_refl _) with
    | some (v, ⟨r, hr⟩) =>
      match h' : lineAt k r with
      | some u' =>
        have hlt' : u'.length < s.length := by have := lineAt_length h'; omega
        mapFrom k d s₀ u' (by omega) ((key, v) :: acc)
      | none => some (((key, v) :: acc).reverse, ⟨r, by omega⟩)
    | none => none
  | none => none
termination_by (s.length, 0)
decreasing_by
  · exact lex_left hlt
  · exact lex_left hlt'

end

/-- The value that `o` reads, if it leaves only blank and comment lines. -/
def finish {s₀ : List Char} (o : Option (Value × Rest s₀)) : Option Value :=
  o.bind fun p => if commentLines p.2.1 = [] then some p.1 else none

/-- `Document`, within depth `d`. -/
def document (d : Nat) (s : List Char) : Option Value :=
  if marker s then
    match s with
    | '-' :: '-' :: '-' :: t => finish (blockAfter (-1) false d t t (Nat.le_refl _))
    | _ => none
  else if s = [] then none
  else finish (blockLines (-1) false d s s (Nat.le_refl _))

/-- `Ends`. -/
def ends (s : List Char) : Bool :=
  match s with
  | [] => true
  | '.' :: '.' :: '.' :: t =>
    match h : restOfLine? false t with
    | some r =>
      have : (commentLines r).length < ('.' :: '.' :: '.' :: t).length := by
        have := commentLines_length r
        have := restOfLine?_length_le h
        simp only [List.length_cons]
        omega
      ends (commentLines r)
    | none => false
  | _ => false
termination_by s.length

/-- The text after the byte order mark that starts it, if any. -/
def dropBom : List Char → List Char
  | '\uFEFF' :: t => t
  | t => t

/-- `Text`, within depth `d`: the value of the text `cs`. -/
def text (d : Nat) (cs : List Char) : Option Value :=
  match splitLoop (commentLines (dropBom cs)) [] with
  | (doc, rest) => if ends rest then document d doc else none

/-- The number of bytes of the UTF-8 encoding of `cs`. -/
def utf8Length (cs : List Char) : Nat := cs.foldl (fun n c => n + c.utf8Size) 0

/-- The offset of the first byte from `i` on at which `b` stops being UTF-8, after the bytes that `st` holds. -/
def utf8Stop (b : ByteArray) (i : Nat) (st : Utf8.State) : Nat :=
  if h : i < b.size then
    match Utf8.step st b[i] with
    | none => i
    | some (st', _) => utf8Stop b (i + 1) st'
  else i
termination_by b.size - i

/-- Why `text d cs` refuses `cs`: an error at the byte offset of what it concerns. A document outside the subset and
one nested deeper than `d` share a message, since telling them apart would take reading without the bound, which is
there so that no text makes reading recurse deeper than it. -/
def refusal (d : Nat) (cs : List Char) : ReadError :=
  let body := commentLines (dropBom cs)
  let at_ (r : List Char) : Nat := utf8Length cs - utf8Length r
  match splitLoop body [] with
  | (doc, rest) =>
    if doc.isEmpty then ⟨at_ body, "the text holds no document"⟩
    else if (document d doc).isNone then
      ⟨at_ body, s!"the document is not in the subset of YAML that this reader reads, or nests deeper than {d}"⟩
    else ⟨at_ rest, "the text goes on after its document"⟩

/-- The value that the bytes `b` hold as a YAML text, read within depth `maxDepth`. -/
def read (maxDepth : Nat) (b : ByteArray) : Except ReadError Value :=
  match String.fromUTF8? b with
  | some s =>
    match text maxDepth s.toList with
    | some v => .ok v
    | none => .error (refusal maxDepth s.toList)
  | none => .error ⟨utf8Stop b 0 .idle, "not UTF-8"⟩

end ExactJSON.YAML

end
