module

public import Solution.ExactJSON.TOML.Lex
public import Solution.ExactJSON.TOML.Table
public import ExactJSON.Canonical
public import Solution.ExactJSON.TextReader

/-!
The reader of the TOML texts of `ExactTOML.Grammar`. A function for each relation reads what it relates, within a
bound on depth, at a position of the text; each takes the position `p₀` it was called at, and `p`, no earlier, where it
reads, so that what it leaves is no earlier than `p₀`. The expressions are read one at a time, each built into the
table as it is read, by the operations of `ExactTOML.Table`.

The bound on depth is spent as it is used: an array or inline table spends one level, a key one level a name, and
each table or array of tables that the current table is in spends what it adds to the depth of the root. So the
reader refuses a text nested deeper than the bound where it goes past the bound, and never recurses deeper than the
bound, whatever the text.
-/

@[expose] public section

namespace ExactJSON.TOML

open String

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

/-- Why the reader refuses a text, at the position `pos` of it. -/
structure Fail (s : Slice) where
  pos : s.Pos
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

variable {s : Slice}

/-- The position of the name of the names `ps` that `why` is at, each name with its position; `p` when none is. -/
def nameAt (ps : List (String × s.Pos)) (why : Why) (p : s.Pos) : s.Pos :=
  ((ps.drop (ps.length - why.rest)).head?.map (·.2)).getD p

/-- Whether `inf` or `nan` is at `p`, after a sign if there is one: floats that no value holds. -/
def infNanAt (p : s.Pos) : Bool :=
  (matchAt? (signAt p).2 ['i', 'n', 'f']).isSome || (matchAt? (signAt p).2 ['n', 'a', 'n']).isSome

/-! ### Keys and values -/

/-- `Key` at `p`, after the names `acc`, reversed, with at most `n` more names: the names, each with its position,
and where it stops. -/
def keyLoop (n : Nat) (p₀ p : s.Pos) (hp : p₀ ≤ p) (acc : List (String × s.Pos)) :
    Except (Fail s) (List (String × s.Pos) × After p₀) :=
  match hk : simpleKeyAt? p with
  | none => .error ⟨p, .key⟩
  | some (k, r) =>
    if n = 0 then .error ⟨p, .deep⟩
    else
      match hw : next? (wsAt r) with
      | some (c, t) =>
        if c = '.' then
          keyLoop (n - 1) p₀ (wsAt t)
            (Std.le_trans hp (Std.le_of_lt (Std.lt_of_lt_of_le (Std.lt_trans (Std.lt_of_lt_of_le
              (lt_of_simpleKeyAt? hk) (le_wsAt r)) (lt_of_next? hw)) (le_wsAt t)))) ((k, p) :: acc)
        else .ok (((k, p) :: acc).reverse, ⟨r, Std.le_trans hp (Std.le_of_lt (lt_of_simpleKeyAt? hk))⟩)
      | none => .ok (((k, p) :: acc).reverse, ⟨r, Std.le_trans hp (Std.le_of_lt (lt_of_simpleKeyAt? hk))⟩)
termination_by p
decreasing_by
  exact Std.lt_of_lt_of_le (Std.lt_trans (Std.lt_of_lt_of_le (lt_of_simpleKeyAt? hk) (le_wsAt r)) (lt_of_next? hw))
    (le_wsAt t)

/-- A scalar at `p`: its value and where it stops. -/
def scalarVal (p₀ p : s.Pos) (hp : p₀ ≤ p) : Except (Fail s) (Value × After p₀) :=
  match hv : scalarAt? p with
  | some (v, r) => .ok (v, ⟨r, Std.le_trans hp (le_of_scalarAt? hv)⟩)
  | none => .error ⟨p, if infNanAt p then .infNan else .value⟩

mutual

/-- `Val` at `p`, within depth `d`: the value and where it stops. -/
def val (d : Nat) (p₀ p : s.Pos) (hp : p₀ ≤ p) : Except (Fail s) (Value × After p₀) :=
  match hn : next? p with
  | some (c, t) =>
    if c = '[' then
      if d = 0 then .error ⟨p, .deep⟩
      else
        match values (d - 1) p₀ (wscnAt t) (Std.le_trans hp (Std.le_trans (Std.le_of_lt (lt_of_next? hn))
            (le_wscnAt t))) [] with
        | .ok (xs, r) => .ok (.array xs.toArray, r)
        | .error e => .error e
    else if c = '{' then
      if d = 0 then .error ⟨p, .deep⟩
      else
        match keyVals d p₀ (wscnAt t) (Std.le_trans hp (Std.le_trans (Std.le_of_lt (lt_of_next? hn))
            (le_wscnAt t))) #[] ∅ with
        | .ok ((ms, ix), r) => .ok (Tree.toValue (.table .header ms ix), r)
        | .error e => .error e
    else scalarVal p₀ p hp
  | none => scalarVal p₀ p hp
termination_by (p.rest.length, 0)
decreasing_by
  all_goals exact lex_left (rest_length_lt (Std.lt_of_lt_of_le (lt_of_next? hn) (le_wscnAt t)))

/-- `Values` at `p`, within depth `d`, after the values `acc`, reversed: the values and where they stop. -/
def values (d : Nat) (p₀ p : s.Pos) (hp : p₀ ≤ p) (acc : List Value) :
    Except (Fail s) (List Value × After p₀) :=
  match hm : matchAt? p [']'] with
  | some r => .ok (acc.reverse, ⟨r, Std.le_trans hp (by
      rw [le_iff_length, matchAt?_some.mp hm, List.singleton_append, List.length_cons]; omega)⟩)
  | none =>
    match val d p p (Std.le_refl p) with
    | .error e => .error e
    | .ok (x, ⟨t, ht⟩) =>
      match hw : next? (wscnAt t) with
      | some (c, u) =>
        if c = ']' then
          .ok ((x :: acc).reverse, ⟨u, Std.le_trans hp (Std.le_trans ht (Std.le_trans (le_wscnAt t)
            (Std.le_of_lt (lt_of_next? hw))))⟩)
        else if c = ',' then
          values d p₀ (wscnAt u) (Std.le_trans hp (Std.le_trans ht (Std.le_trans (le_wscnAt t)
            (Std.le_trans (Std.le_of_lt (lt_of_next? hw)) (le_wscnAt u))))) (x :: acc)
        else .error ⟨wscnAt t, .arrayEnd⟩
      | none => .error ⟨wscnAt t, .arrayEnd⟩
termination_by (p.rest.length, 1)
decreasing_by
  · exact lex_right (Nat.le_refl _) (by decide)
  · exact lex_left (rest_length_lt (Std.lt_of_le_of_lt ht (Std.lt_of_le_of_lt (le_wscnAt t)
      (Std.lt_of_lt_of_le (lt_of_next? hw) (le_wscnAt u)))))

/-- `KeyVals` at `p`, within depth `d`, its pairs put in the members `ms` with index `ix` as those of an inline
table: the members, their index, and where they stop. -/
def keyVals (d : Nat) (p₀ p : s.Pos) (hp : p₀ ≤ p) (ms : Array (String × Tree)) (ix : Index) :
    Except (Fail s) (Entries × After p₀) :=
  match hm : matchAt? p ['}'] with
  | some r => .ok ((ms, ix), ⟨r, Std.le_trans hp (by
      rw [le_iff_length, matchAt?_some.mp hm, List.singleton_append, List.length_cons]; omega)⟩)
  | none =>
    match keyVal d p with
    | .error e => .error e
    | .ok ((ps, v), ⟨t, ht⟩) =>
      match tput 0 ms ix (ps.map (·.1)) v with
      | .error why => .error ⟨nameAt ps why p, .clash why .inline⟩
      | .ok (ms', ix') =>
        match hw : next? (wscnAt t) with
        | some (c, u) =>
          if c = '}' then
            .ok ((ms', ix'), ⟨u, Std.le_trans hp (Std.le_trans (Std.le_of_lt ht) (Std.le_trans (le_wscnAt t)
              (Std.le_of_lt (lt_of_next? hw))))⟩)
          else if c = ',' then
            keyVals d p₀ (wscnAt u) (Std.le_trans hp (Std.le_trans (Std.le_of_lt ht) (Std.le_trans (le_wscnAt t)
              (Std.le_trans (Std.le_of_lt (lt_of_next? hw)) (le_wscnAt u))))) ms' ix'
          else .error ⟨wscnAt t, .inlineEnd⟩
        | none => .error ⟨wscnAt t, .inlineEnd⟩
termination_by (p.rest.length, 1)
decreasing_by
  · exact lex_right (Nat.le_refl _) (by decide)
  · exact lex_left (rest_length_lt (Std.lt_trans ht (Std.lt_of_le_of_lt (le_wscnAt t)
      (Std.lt_of_lt_of_le (lt_of_next? hw) (le_wscnAt u)))))

/-- `KeyVal` at `p`, within depth `d`: its names, each with its position, the value, and where it stops, which is
after `p`. -/
def keyVal (d : Nat) (p : s.Pos) : Except (Fail s) ((List (String × s.Pos) × Value) × {q : s.Pos // p < q}) :=
  match keyLoop d p p (Std.le_refl p) [] with
  | .error e => .error e
  | .ok (ps, ⟨t, ht⟩) =>
    match hw : next? (wsAt t) with
    | some (c, u) =>
      if c = '=' then
        match val (d - ps.length) (wsAt u) (wsAt u) (Std.le_refl _) with
        | .ok (v, ⟨r, hr⟩) => .ok ((ps, v), ⟨r, Std.lt_of_lt_of_le (Std.lt_of_le_of_lt (Std.le_trans ht (le_wsAt t))
            (Std.lt_of_lt_of_le (lt_of_next? hw) (le_wsAt u))) hr⟩)
        | .error e => .error e
      else .error ⟨wsAt t, .equals⟩
    | none => .error ⟨wsAt t, .equals⟩
termination_by (p.rest.length, 0)
decreasing_by
  exact lex_left (rest_length_lt (Std.lt_of_le_of_lt (Std.le_trans ht (le_wsAt t))
    (Std.lt_of_lt_of_le (lt_of_next? hw) (le_wsAt u))))

end

/-! ### Expressions -/

/-- `Expressions` at `p`, read within depth `d` and built into the root members `root` with index `index`: those of
the expressions before, the current table named `current`, after `headers` headers. The root's members and index at
the end. -/
def exprs (d : Nat) (p : s.Pos) (root : Array (String × Tree)) (index : Index) (current : List String)
    (headers : Nat) : Except (Fail s) Entries :=
  if hp : p = s.endPos then .ok (root, index)
  else
    match hm : matchAt? (wsAt p) ['[', '['] with
    | some t =>
      match keyLoop (d - 1) (wsAt t) (wsAt t) (Std.le_refl _) [] with
      | .error e => .error e
      | .ok (ps, ⟨u, hu⟩) =>
        match hu' : matchAt? (wsAt u) [']', ']'] with
        | some w =>
          match hl : endOfLineAt? w with
          | none => .error ⟨(commentAt? (wsAt w)).getD (wsAt w), .lineEnd⟩
          | some r =>
            have hlt : p < r := by
              have := le_iff_length.mp (le_wsAt p)
              have := lt_iff_length.mp (lt_of_matchAt? hm (by simp))
              have := le_iff_length.mp (le_wsAt t)
              have := le_iff_length.mp hu
              have := le_iff_length.mp (le_wsAt u)
              have := lt_iff_length.mp (lt_of_matchAt? hu' (by simp))
              have := le_iff_length.mp (le_of_endOfLineAt? hl)
              rw [lt_iff_length]
              omega
            match tunderHeader tappend (ps.map (·.1)) root index with
            | .error why => .error ⟨nameAt ps why (wsAt t), .clash why .arrayHeader⟩
            | .ok (root', index') =>
              if tpathDepth (ps.map (·.1)) root' index' + 1 ≤ d then
                exprs d r root' index' (ps.map (·.1)) (headers + 1)
              else .error ⟨wsAt t, .deep⟩
        | none => .error ⟨wsAt u, .arrayHeaderEnd⟩
    | none =>
      match hm' : matchAt? (wsAt p) ['['] with
      | some t =>
        match keyLoop (d - 1) (wsAt t) (wsAt t) (Std.le_refl _) [] with
        | .error e => .error e
        | .ok (ps, ⟨u, hu⟩) =>
          match hu' : matchAt? (wsAt u) [']'] with
          | some w =>
            match hl : endOfLineAt? w with
            | none => .error ⟨(commentAt? (wsAt w)).getD (wsAt w), .lineEnd⟩
            | some r =>
              have hlt : p < r := by
                have := le_iff_length.mp (le_wsAt p)
                have := lt_iff_length.mp (lt_of_matchAt? hm' (by simp))
                have := le_iff_length.mp (le_wsAt t)
                have := le_iff_length.mp hu
                have := le_iff_length.mp (le_wsAt u)
                have := lt_iff_length.mp (lt_of_matchAt? hu' (by simp))
                have := le_iff_length.mp (le_of_endOfLineAt? hl)
                rw [lt_iff_length]
                omega
              match tunderHeader tdefine (ps.map (·.1)) root index with
              | .error why => .error ⟨nameAt ps why (wsAt t), .clash why .header⟩
              | .ok (root', index') =>
                if tpathDepth (ps.map (·.1)) root' index' + 1 ≤ d then
                  exprs d r root' index' (ps.map (·.1)) (headers + 1)
                else .error ⟨wsAt t, .deep⟩
          | none => .error ⟨wsAt u, .headerEnd⟩
      | none =>
        match hl : endOfLineAt? p with
        | some r =>
          have hlt : p < r := lt_of_endOfLineAt? hl hp
          exprs d r root index current headers
        | none =>
          match keyVal (d - tpathDepth current root index) (wsAt p) with
          | .error e => .error e
          | .ok ((ps, v), ⟨t, ht⟩) =>
            match hl' : endOfLineAt? t with
            | none => .error ⟨(commentAt? (wsAt t)).getD (wsAt t), .lineEnd⟩
            | some r =>
              have hlt : p < r := Std.lt_of_lt_of_le (Std.lt_of_le_of_lt (le_wsAt p) ht) (le_of_endOfLineAt? hl')
              match twithin (fun ms ix => tput headers ms ix (ps.map (·.1)) v) current root index with
              | .error why => .error ⟨nameAt ps why (wsAt p), .clash why .keyval⟩
              | .ok (root', index') => exprs d r root' index' current headers
termination_by p
decreasing_by all_goals exact hlt

/-- The value that the text `s` holds, read within depth `d`. -/
def text (d : Nat) (s : Slice) : Except (Fail s) Value :=
  match exprs d s.startPos #[] ∅ [] 0 with
  | .error e => .error e
  | .ok (root, index) =>
    let v := Tree.toValue (.table .header root index)
    if depthF v ≤ d then .ok v else .error ⟨s.endPos, .deep⟩

/-! ### Bytes -/

/-- Why `text d s` refuses `s`: an error at the byte offset of the position where it stopped. -/
def refusal (d : Nat) (s : Slice) (f : Fail s) : ReadError :=
  if (next? s.startPos).map (·.1) = some '\uFEFF' then ⟨0, "the text starts with a byte order mark"⟩
  else ⟨f.pos.offset.byteIdx, f.problem.message d⟩

/-- The value that the bytes `b` hold as a TOML text, read within depth `maxDepth`. -/
def read (maxDepth : Nat) (b : ByteArray) : Except ReadError Value :=
  readUtf8 b fun t => (text maxDepth t.toSlice).mapError (refusal maxDepth t.toSlice)

end ExactJSON.TOML

end
