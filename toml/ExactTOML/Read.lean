module

public import ExactTOML.Lex
public import ExactTOML.Table
public import ExactJSON.Canonical
public import ExactJSON.Utf8

/-!
The reader of the TOML texts of `ExactTOML.Grammar`. A function for each relation reads what it relates, within a
bound on depth; each takes the input `s₀` it was called on, and `s`, no longer, where it reads, so that what it leaves
is no longer than `s₀`. The expressions are read one at a time, each built into the table as it is read, by the
operations of `ExactTOML.Table`.

The bound on depth is spent as it is used: an array or inline table spends one level, a key one level a name, and
each table or array of tables that the current table is in spends what it adds to the depth of the root. So the
reader refuses a text nested deeper than the bound where it goes past the bound, and never recurses deeper than the
bound, whatever the text.
-/

@[expose] public section

namespace ExactJSON.TOML

/-- What a function leaves of its input `s₀`: a list no longer than `s₀`. -/
abbrev Rest (s₀ : List Char) : Type := {r : List Char // r.length ≤ s₀.length}

theorem lex_left {a b i j : Nat} (h : a < b) : Prod.Lex (· < ·) (· < ·) (a, i) (b, j) := Prod.Lex.left _ _ h

theorem lex_right {a b i j : Nat} (h : a ≤ b) (hij : i < j) : Prod.Lex (· < ·) (· < ·) (a, i) (b, j) := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ hij

/-! ### Why a text is refused -/

/-- What a key belongs to, when building its table fails. -/
inductive Op where
  /-- A key/value pair of a section. -/
  | keyval
  /-- A key/value pair of an inline table. -/
  | inline
  /-- The header of a table. -/
  | header
  /-- The header of an array of tables. -/
  | arrayHeader

/-- What the reader expected, or what it refuses. -/
inductive Problem where
  | value
  | infNan
  | key
  | equals
  | arrayEnd
  | inlineEnd
  | headerEnd
  | arrayHeaderEnd
  | lineEnd
  | deep
  | clash (why : Why) (op : Op)

/-- Why the reader refuses a text, at the rest `rest` of it. -/
structure Fail where
  rest : List Char
  problem : Problem

/-- What a node is, as a phrase. -/
def Clash.noun : Clash → String
  | .value => "a value"
  | .inlineTable => "an inline table"
  | .array => "an array"
  | .implicit => "a table that a header made for a table under it"
  | .header => "a table that a header defined"
  | .dotted => "a table that dotted keys made"
  | .tables => "an array of tables"

/-- Why a key does not build its table, as a sentence. -/
def Why.message (why : Why) : Op → String
  | .keyval | .inline =>
    if why.defines then "the key is defined twice"
    else if why.clash = .implicit ∨ why.clash = .header ∨ why.clash = .dotted then
      "the dotted key extends a table that it does not define"
    else s!"the dotted key extends {why.clash.noun}"
  | .header =>
    if why.defines then
      if why.clash = .header ∨ why.clash = .dotted then "the table is defined twice"
      else s!"the header names {why.clash.noun}"
    else s!"the header's key goes through {why.clash.noun}"
  | .arrayHeader =>
    if why.defines then s!"the header appends to {why.clash.noun}, not to an array of tables"
    else s!"the header's key goes through {why.clash.noun}"

/-- What the reader expected, or what it refuses, as a sentence, within depth `d`. -/
def Problem.message (d : Nat) : Problem → String
  | .value => "expected a value"
  | .infNan => "inf and nan have no exact decimal value"
  | .key => "expected a key"
  | .equals => "expected `=` after the key"
  | .arrayEnd => "expected `,` or `]` after the array's value"
  | .inlineEnd => "expected `,` or `}` after the inline table's key/value pair"
  | .headerEnd => "expected `]` after the header's key"
  | .arrayHeaderEnd => "expected `]]` after the header's key"
  | .lineEnd => "expected a newline or the end of the text"
  | .deep => s!"nesting deeper than {d}"
  | .clash why op => why.message op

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
  match hk : simpleKeyF? s with
  | none => .error ⟨s, .key⟩
  | some (k, r) =>
    if n = 0 then .error ⟨s, .deep⟩
    else
      match hw : ws r with
      | '.' :: t =>
        have hlt : (ws t).length < s.length := by
          have h1 := simpleKeyF?_length hk
          have h2 := ws_length r
          have h3 := ws_length t
          rw [hw, List.length_cons] at h2
          omega
        keyLoop (n - 1) s₀ (ws t) (by omega) ((k, s) :: acc)
      | _ => .ok (((k, s) :: acc).reverse, ⟨r, by have := simpleKeyF?_length hk; omega⟩)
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
    match hv : scalarF? s with
    | some (v, r) => .ok (v, ⟨r, by have := scalarF?_length hv; omega⟩)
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
    Except Fail (Members × Rest s₀) :=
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
    (headers : Nat) : Except Fail Members :=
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
    let v := sortedF (Tree.toValue (.table .header root index))
    if depthF v ≤ d then .ok v else .error ⟨[], .deep⟩

/-! ### Bytes -/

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

/-- Why `text d cs` refuses `cs`: an error at the byte offset of the rest where it stopped. -/
def refusal (d : Nat) (cs : List Char) (f : Fail) : ReadError :=
  if cs.head? = some '\uFEFF' then ⟨0, "the text starts with a byte order mark"⟩
  else ⟨utf8Length cs - utf8Length f.rest, f.problem.message d⟩

/-- The value that the bytes `b` hold as a TOML text, read within depth `maxDepth`. -/
def read (maxDepth : Nat) (b : ByteArray) : Except ReadError Value :=
  match String.fromUTF8? b with
  | some s =>
    match text maxDepth s.toList with
    | .ok v => .ok v
    | .error f => .error (refusal maxDepth s.toList f)
  | none => .error ⟨utf8Stop b 0 .idle, "not UTF-8"⟩

end ExactJSON.TOML

end
