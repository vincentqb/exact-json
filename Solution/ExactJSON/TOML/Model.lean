module

public import Solution.ExactJSON.TOML.Read

/-!
The reader of lists of characters that the proofs are about: the reader of `ExactTOML.Read` with the text as the list
of its characters, and the functions of `ExactTOML.Grammar` for its lexical functions. A function for each relation
reads what it relates, within a bound on depth; each takes the input `s₀` it was called on, and `s`, no longer, where
it reads, so that what it leaves is no longer than `s₀`. `ExactTOML.ReadLaws` shows that it reads exactly what the
relations hold, and `ExactTOML.Simulation` that the reader of `ExactTOML.Read` computes what it computes on the rest of
the text at each position.
-/

@[expose] public section

namespace ExactJSON.TOML.Model

/-- Why the reader refuses a text, at the rest `rest` of it. -/
structure Fail where
  rest : List Char
  problem : Problem

/-- The text from the name of the names `ps` that `why` is at, each name with the text from it; `s` when none is. -/
def nameAt (ps : List (String × List Char)) (why : Why) (s : List Char) : List Char :=
  ((ps.drop (ps.length - why.rest)).head?.map (·.2)).getD s

/-- Whether `inf` or `nan` starts `s`, after a sign if there is one: floats that no value holds. -/
def infNan (s : List Char) : Bool :=
  match (sign s).2 with
  | 'i' :: 'n' :: 'f' :: _ => true
  | 'n' :: 'a' :: 'n' :: _ => true
  | _ => false

/-! ### Keys and values -/

/-- `Key` at the head of `s`, after the names `acc`, reversed, with at most `n` more names: the names, each with the
text from it on, and the rest. -/
def keyLoop (n : Nat) (s₀ s : List Char) (hs : s.length ≤ s₀.length) (acc : List (String × List Char)) :
    Except Fail (List (String × List Char) × Rest s₀) :=
  match hk : simpleKey? s with
  | none => .error ⟨s, .key⟩
  | some (k, r) =>
    if n = 0 then .error ⟨s, .deep⟩
    else
      match hw : ws r with
      | '.' :: t =>
        have hlt : (ws t).length < s.length := by
          have h1 := simpleKey?_length hk
          have h2 := ws_length r
          have h3 := ws_length t
          rw [hw, List.length_cons] at h2
          omega
        keyLoop (n - 1) s₀ (ws t) (by omega) ((k, s) :: acc)
      | _ => .ok (((k, s) :: acc).reverse, ⟨r, by have := simpleKey?_length hk; omega⟩)
termination_by s.length

mutual

/-- `Val` at the head of `s`, within depth `d`: the value and the rest. -/
def val (d : Nat) (s₀ s : List Char) (hs : s.length ≤ s₀.length) : Except Fail (Value × Rest s₀) :=
  match s, hs with
  | '[' :: t, hs =>
    if d = 0 then .error ⟨'[' :: t, .deep⟩
    else
      have hw : (wscn t).length < ('[' :: t).length := by
        have := wscn_length t
        simp only [List.length_cons]
        omega
      match values (d - 1) s₀ (wscn t) (by omega) [] with
      | .ok (xs, r) => .ok (.array xs.toArray, r)
      | .error e => .error e
  | '{' :: t, hs =>
    if d = 0 then .error ⟨'{' :: t, .deep⟩
    else
      have hw : (wscn t).length < ('{' :: t).length := by
        have := wscn_length t
        simp only [List.length_cons]
        omega
      match keyVals d s₀ (wscn t) (by omega) #[] ∅ with
      | .ok ((ms, ix), r) => .ok (Tree.toValue (.table .header ms ix), r)
      | .error e => .error e
  | s, hs =>
    match hv : scalar? s with
    | some (v, r) => .ok (v, ⟨r, by have := scalar?_length hv; omega⟩)
    | none => .error ⟨s, if infNan s then .infNan else .value⟩
termination_by (s.length, 0)
decreasing_by all_goals exact lex_left hw

/-- `Values` at the head of `s`, within depth `d`, after the values `acc`, reversed: the values and the rest. -/
def values (d : Nat) (s₀ s : List Char) (hs : s.length ≤ s₀.length) (acc : List Value) :
    Except Fail (List Value × Rest s₀) :=
  match s, hs with
  | ']' :: r, hs => .ok (acc.reverse, ⟨r, by simp only [List.length_cons] at hs; omega⟩)
  | s, hs =>
    match val d s s (Nat.le_refl _) with
    | .error e => .error e
    | .ok (x, ⟨t, ht⟩) =>
      match hw : wscn t with
      | ']' :: r =>
        .ok ((x :: acc).reverse, ⟨r, by
          have h1 := wscn_length t
          rw [hw, List.length_cons] at h1
          omega⟩)
      | ',' :: u =>
        have hlt : (wscn u).length < s.length := by
          have h1 := wscn_length t
          have h2 := wscn_length u
          rw [hw, List.length_cons] at h1
          omega
        values d s₀ (wscn u) (by omega) (x :: acc)
      | w => .error ⟨w, .arrayEnd⟩
termination_by (s.length, 1)
decreasing_by
  · exact lex_right (Nat.le_refl _) (by decide)
  · exact lex_left hlt

/-- `KeyVals` at the head of `s`, within depth `d`, its pairs put in the members `ms` with index `ix` as those of an
inline table: the members, their index, and the rest. -/
def keyVals (d : Nat) (s₀ s : List Char) (hs : s.length ≤ s₀.length) (ms : Array (String × Tree)) (ix : Index) :
    Except Fail (Entries × Rest s₀) :=
  match s, hs with
  | '}' :: r, hs => .ok ((ms, ix), ⟨r, by simp only [List.length_cons] at hs; omega⟩)
  | s, hs =>
    match keyVal d s with
    | .error e => .error e
    | .ok ((ps, v), ⟨t, ht⟩) =>
      match tput 0 ms ix (ps.map (·.1)) v with
      | .error why => .error ⟨nameAt ps why s, .clash why .inline⟩
      | .ok (ms', ix') =>
        match hw : wscn t with
        | '}' :: r =>
          .ok ((ms', ix'), ⟨r, by
            have h1 := wscn_length t
            rw [hw, List.length_cons] at h1
            omega⟩)
        | ',' :: u =>
          have hlt : (wscn u).length < s.length := by
            have h1 := wscn_length t
            have h2 := wscn_length u
            rw [hw, List.length_cons] at h1
            omega
          keyVals d s₀ (wscn u) (by omega) ms' ix'
        | w => .error ⟨w, .inlineEnd⟩
termination_by (s.length, 1)
decreasing_by
  · exact lex_right (Nat.le_refl _) (by decide)
  · exact lex_left hlt

/-- `KeyVal` at the head of `s`, within depth `d`: its names, each with the text from it on, the value, and the
rest, which is shorter than `s`. -/
def keyVal (d : Nat) (s : List Char) :
    Except Fail ((List (String × List Char) × Value) × {r : List Char // r.length < s.length}) :=
  match keyLoop d s s (Nat.le_refl _) [] with
  | .error e => .error e
  | .ok (ps, ⟨t, ht⟩) =>
    match hw : ws t with
    | '=' :: u =>
      have hlt : (ws u).length < s.length := by
        have h1 := ws_length t
        have h2 := ws_length u
        rw [hw, List.length_cons] at h1
        omega
      match val (d - ps.length) (ws u) (ws u) (Nat.le_refl _) with
      | .ok (v, ⟨r, hr⟩) => .ok ((ps, v), ⟨r, by omega⟩)
      | .error e => .error e
    | w => .error ⟨w, .equals⟩
termination_by (s.length, 0)
decreasing_by exact lex_left hlt

end

/-! ### Expressions -/

/-- `Expressions` at the head of `s`, read within depth `d` and built into the root members `root` with index `index`:
those of the expressions before, the current table named `current`, after `headers` headers. The root's members and
index at the end. -/
def exprs (d : Nat) (s : List Char) (root : Array (String × Tree)) (index : Index) (current : List String)
    (headers : Nat) : Except Fail Entries :=
  match s with
  | [] => .ok (root, index)
  | c :: s' =>
    match hw : ws (c :: s') with
    | '[' :: '[' :: t =>
      match keyLoop (d - 1) (ws t) (ws t) (Nat.le_refl _) [] with
      | .error e => .error e
      | .ok (ps, ⟨u, hu⟩) =>
        match hu' : ws u with
        | ']' :: ']' :: w =>
          match hl : endOfLine? w with
          | none => .error ⟨(comment? (ws w)).getD (ws w), .lineEnd⟩
          | some r =>
            have hlt : r.length < (c :: s').length := by
              have h1 := ws_length (c :: s')
              have h2 := ws_length t
              have h3 := ws_length u
              have h4 := endOfLine?_length_le hl
              rw [hw] at h1
              rw [hu'] at h3
              simp only [List.length_cons] at h1 h3 ⊢
              omega
            match tunderHeader tappend (ps.map (·.1)) root index with
            | .error why => .error ⟨nameAt ps why (ws t), .clash why .arrayHeader⟩
            | .ok (root', index') =>
              if tpathDepth (ps.map (·.1)) root' index' + 1 ≤ d then
                exprs d r root' index' (ps.map (·.1)) (headers + 1)
              else .error ⟨ws t, .deep⟩
        | w => .error ⟨w, .arrayHeaderEnd⟩
    | '[' :: t =>
      match keyLoop (d - 1) (ws t) (ws t) (Nat.le_refl _) [] with
      | .error e => .error e
      | .ok (ps, ⟨u, hu⟩) =>
        match hu' : ws u with
        | ']' :: w =>
          match hl : endOfLine? w with
          | none => .error ⟨(comment? (ws w)).getD (ws w), .lineEnd⟩
          | some r =>
            have hlt : r.length < (c :: s').length := by
              have h1 := ws_length (c :: s')
              have h2 := ws_length t
              have h3 := ws_length u
              have h4 := endOfLine?_length_le hl
              rw [hw] at h1
              rw [hu'] at h3
              simp only [List.length_cons] at h1 h3 ⊢
              omega
            match tunderHeader tdefine (ps.map (·.1)) root index with
            | .error why => .error ⟨nameAt ps why (ws t), .clash why .header⟩
            | .ok (root', index') =>
              if tpathDepth (ps.map (·.1)) root' index' + 1 ≤ d then
                exprs d r root' index' (ps.map (·.1)) (headers + 1)
              else .error ⟨ws t, .deep⟩
        | w => .error ⟨w, .headerEnd⟩
    | _ =>
      match hl : endOfLine? (c :: s') with
      | some r =>
        have hlt : r.length < (c :: s').length := by
          rcases endOfLine?_length hl with h | h
          · exact h
          · cases h
        exprs d r root index current headers
      | none =>
        match keyVal (d - tpathDepth current root index) (ws (c :: s')) with
        | .error e => .error e
        | .ok ((ps, v), ⟨t, ht⟩) =>
          match hl' : endOfLine? t with
          | none => .error ⟨(comment? (ws t)).getD (ws t), .lineEnd⟩
          | some r =>
            have hlt : r.length < (c :: s').length := by
              have h1 := ws_length (c :: s')
              have h2 := endOfLine?_length_le hl'
              omega
            match twithin (fun ms ix => tput headers ms ix (ps.map (·.1)) v) current root index with
            | .error why => .error ⟨nameAt ps why (ws (c :: s')), .clash why .keyval⟩
            | .ok (root', index') => exprs d r root' index' current headers
termination_by s.length
decreasing_by all_goals exact hlt

/-- The value that the text `cs` holds, read within depth `d`. -/
def text (d : Nat) (cs : List Char) : Except Fail Value :=
  match exprs d cs #[] ∅ [] 0 with
  | .error e => .error e
  | .ok (root, index) =>
    let v := Tree.toValue (.table .header root index)
    if depthF v ≤ d then .ok v else .error ⟨[], .deep⟩

end ExactJSON.TOML.Model

end
