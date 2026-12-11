module

public import Solution.ExactJSON.YAML.Lex
public import ExactJSON.Rfc8259Reader
public import Solution.ExactJSON.TextReader

/-!
The reader of the YAML texts of `ExactYAML.Grammar`: a function for each relation, which tries the relation's
alternatives in its order and reads within a bound on the depth of the value. Each reads at a position of the text;
it takes the position `p₀` it was called at, and `p`, no earlier, where it reads, so that what it leaves is no earlier
than `p₀`. The document is read as the text between the positions where it starts and ends, so that the functions see
its end as the end of their input, as the relations do.
-/

@[expose] public section

namespace ExactJSON.YAML

open String

variable {s : Slice}

/-- The table of the members `ms`, as RFC 8259's reader builds it: in key order, unless a key repeats. -/
def table? (ms : List (String × Value)) : Option Value :=
  (Rfc8259.table ms).toOption

/-- The position after the `:` after white space at `r`, if the `:` is at most 1024 characters after `p`. -/
def colonAt? (p r : s.Pos) : Option s.Pos :=
  match next? (dropWhileAt white r) with
  | some (c, u) =>
    if c = ':' then
      if withinAt p (dropWhileAt white r) 1024 then some u else none
    else none
  | none => none

theorem lt_of_colonAt? {p r u : s.Pos} (h : colonAt? p r = some u) : r < u := by
  unfold colonAt? at h
  split at h
  · rename_i c u' hn
    split at h
    · split at h
      · cases h
        exact Std.lt_of_le_of_lt (le_dropWhileAt white r) (lt_of_next? hn)
      · cases h
    · cases h
  · cases h

/-- The key of a block mapping entry at `p` (`blockKey?`), the white space and the `:` after it, of at most 1024
characters before the `:`: the key and the position after the `:`. A plain key is resolved only when a `:` follows
it. -/
def mapKeyAt? (p : s.Pos) : Option (String × s.Pos) :=
  match quotedAt? p with
  | some (t, r) => (colonAt? p r).map (t, ·)
  | none =>
    match plainSpanAt? false p with
    | some r =>
      match colonAt? p r with
      | some u =>
        match resolveS (textBetween p r) with
        | some (.string k) => some (k, u)
        | _ => none
      | none => none
    | none => none

theorem lt_of_mapKeyAt? {p u : s.Pos} {key : String} (h : mapKeyAt? p = some (key, u)) : p < u := by
  unfold mapKeyAt? at h
  split at h
  · rename_i t r hq
    obtain ⟨u', hu, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact Std.lt_trans (lt_of_quotedAt? hq) (lt_of_colonAt? hu)
  · split at h
    · rename_i r hr
      split at h
      · rename_i u' hu
        split at h
        · cases h
          exact Std.lt_trans (lt_of_plainSpanAt? hr) (lt_of_colonAt? hu)
        · cases h
      · cases h
    · cases h

/-- A scalar at `p` on one line, quoted, or plain and resolved by the core schema, `inFlow` in a flow collection:
its value and where it stops. -/
def scalarAt (inFlow : Bool) (p₀ p : s.Pos) (hp : p₀ ≤ p) : Option (Value × After p₀) :=
  match hq : quotedAt? p with
  | some (t, r) => some (.string t, ⟨r, Std.le_trans hp (Std.le_of_lt (lt_of_quotedAt? hq))⟩)
  | none =>
    match hp' : plainAt? inFlow p with
    | some (t, r) => (resolveS t).map fun v => (v, ⟨r, Std.le_trans hp (Std.le_of_lt (lt_of_plainAt? hp'))⟩)
    | none => none

mutual

/-- `FlowNode n inFlow` at `p`, within depth `d`: the value and where it stops. -/
def flowNode (n : Int) (inFlow : Bool) (d : Nat) (p₀ p : s.Pos) (hp : p₀ ≤ p) : Option (Value × After p₀) :=
  match hn : next? p with
  | some (c, t) =>
    have hlt : p < sepAt n t := Std.lt_of_lt_of_le (lt_of_next? hn) (le_sepAt n t)
    if c = '[' then
      if d = 0 then none
      else
        match hm : matchAt? (sepAt n t) [']'] with
        | some r => some (.array #[], ⟨r, Std.le_trans hp (Std.le_of_lt (Std.lt_trans hlt
            (lt_of_matchAt? hm (by simp))))⟩)
        | none =>
          (flowEntries n (d - 1) p₀ (sepAt n t) (Std.le_trans hp (Std.le_of_lt hlt)) []).map fun x =>
            (.array x.1.toArray, x.2)
    else if c = '{' then
      if d = 0 then none
      else
        match hm : matchAt? (sepAt n t) ['}'] with
        | some r => some (.table .nil, ⟨r, Std.le_trans hp (Std.le_of_lt (Std.lt_trans hlt
            (lt_of_matchAt? hm (by simp))))⟩)
        | none =>
          (flowPairs n (d - 1) p₀ (sepAt n t) (Std.le_trans hp (Std.le_of_lt hlt)) []).bind fun x =>
            (table? x.1).map fun v => (v, x.2)
    else scalarAt inFlow p₀ p hp
  | none => scalarAt inFlow p₀ p hp
termination_by (p.rest.length, 0)
decreasing_by all_goals exact lex_left (rest_length_lt hlt)

/-- `FlowEntries n` at `p`, within depth `d`, after the entries `acc`, reversed. -/
def flowEntries (n : Int) (d : Nat) (p₀ p : s.Pos) (hp : p₀ ≤ p) (acc : List Value) :
    Option (List Value × After p₀) :=
  match flowNode n true d p p (Std.le_refl p) with
  | none => none
  | some (x, ⟨t, ht⟩) =>
    match hw : next? (sepAt n t) with
    | some (c, u) =>
      have hu : p < u := Std.lt_of_le_of_lt (Std.le_trans ht (le_sepAt n t)) (lt_of_next? hw)
      if c = ']' then some ((x :: acc).reverse, ⟨u, Std.le_trans hp (Std.le_of_lt hu)⟩)
      else if c = ',' then
        match hm : matchAt? (sepAt n u) [']'] with
        | some r => some ((x :: acc).reverse, ⟨r, Std.le_trans hp (Std.le_of_lt (Std.lt_trans hu
            (Std.lt_of_le_of_lt (le_sepAt n u) (lt_of_matchAt? hm (by simp)))))⟩)
        | none =>
          have hlt : p < sepAt n u := Std.lt_of_lt_of_le hu (le_sepAt n u)
          flowEntries n d p₀ (sepAt n u) (Std.le_trans hp (Std.le_of_lt hlt)) (x :: acc)
      else none
    | none => none
termination_by (p.rest.length, 1)
decreasing_by
  · exact lex_right (Nat.le_refl _) (by decide)
  · exact lex_left (rest_length_lt hlt)

/-- `FlowPairs n` at `p`, within depth `d`, after the members `acc`, reversed. -/
def flowPairs (n : Int) (d : Nat) (p₀ p : s.Pos) (hp : p₀ ≤ p) (acc : List (String × Value)) :
    Option (List (String × Value) × After p₀) :=
  match flowPair n d p p (Std.le_refl p) with
  | none => none
  | some (m, ⟨t, ht⟩) =>
    match hw : next? (sepAt n t) with
    | some (c, u) =>
      have hu : p < u := Std.lt_of_le_of_lt (Std.le_trans ht (le_sepAt n t)) (lt_of_next? hw)
      if c = '}' then some ((m :: acc).reverse, ⟨u, Std.le_trans hp (Std.le_of_lt hu)⟩)
      else if c = ',' then
        match hm : matchAt? (sepAt n u) ['}'] with
        | some r => some ((m :: acc).reverse, ⟨r, Std.le_trans hp (Std.le_of_lt (Std.lt_trans hu
            (Std.lt_of_le_of_lt (le_sepAt n u) (lt_of_matchAt? hm (by simp)))))⟩)
        | none =>
          have hlt : p < sepAt n u := Std.lt_of_lt_of_le hu (le_sepAt n u)
          flowPairs n d p₀ (sepAt n u) (Std.le_trans hp (Std.le_of_lt hlt)) (m :: acc)
      else none
    | none => none
termination_by (p.rest.length, 1)
decreasing_by
  · exact lex_right (Nat.le_refl _) (by decide)
  · exact lex_left (rest_length_lt hlt)

/-- `FlowPair n` at `p`, within depth `d`: the member and where it stops. -/
def flowPair (n : Int) (d : Nat) (p₀ p : s.Pos) (hp : p₀ ≤ p) : Option ((String × Value) × After p₀) :=
  ((match hq : quotedAt? p with
    | some (t, u) =>
      match hc : next? (sepAt n u) with
      | some (c, w) =>
        have hlt : p < sepAt n w := Std.lt_of_lt_of_le (Std.lt_trans (lt_of_quotedAt? hq)
          (Std.lt_of_le_of_lt (le_sepAt n u) (lt_of_next? hc))) (le_sepAt n w)
        if c = ':' then
          (flowNode n true d p₀ (sepAt n w) (Std.le_trans hp (Std.le_of_lt hlt))).map fun x => ((t, x.1), x.2)
        else none
      | none => none
    | none => none : Option ((String × Value) × After p₀))).orElse fun _ =>
  match hq : plainAt? true p with
  | some (t, u) =>
    match resolveS t with
    | some (.string k) =>
      match hc : next? (sepAt n u) with
      | some (c, w) =>
        if c = ':' then
          if anyAt (plainSafe true) w then none
          else
            match hx : separateAt? n w with
            | some x =>
              have hlt : p < x := Std.lt_of_lt_of_le (Std.lt_trans (lt_of_plainAt? hq)
                (Std.lt_of_le_of_lt (le_sepAt n u) (lt_of_next? hc))) (le_of_separateAt? hx)
              (flowNode n true d p₀ x (Std.le_trans hp (Std.le_of_lt hlt))).map fun y => ((k, y.1), y.2)
            | none => none
        else none
      | none => none
    | _ => none
  | none => none
termination_by (p.rest.length, 0)
decreasing_by all_goals exact lex_left (rest_length_lt hlt)

/-- `BlockAfter n out` at `p`, within depth `d`: the value and where it stops. -/
def blockAfter (n : Int) (out : Bool) (d : Nat) (p₀ p : s.Pos) (hp : p₀ ≤ p) : Option (Value × After p₀) :=
  ((if hw : anyAt white p = true then
     have hlt : p < dropWhileAt white p := lt_dropWhileAt_white hw
     ((match hd : next? (dropWhileAt white p) with
       | some (c, t) =>
         if c = '|' then
           match hl : literalAt? n t with
           | some (text, r) => some (.string text, ⟨r, Std.le_trans hp (Std.le_trans (Std.le_of_lt (Std.lt_trans hlt
               (lt_of_next? hd))) (le_of_literalAt? hl))⟩)
           | none => none
         else none
       | none => none : Option (Value × After p₀))).orElse fun _ =>
     match flowNode (n + 1) false d p₀ (dropWhileAt white p) (Std.le_trans hp (Std.le_of_lt hlt)) with
     | some (v, ⟨u, hu⟩) =>
       match hr : restOfLineAt? false u with
       | some w => some (v, ⟨commentLinesAt w, Std.le_trans hu (Std.le_trans (le_of_restOfLineAt? hr)
           (le_commentLinesAt w))⟩)
       | none => none
     | none => none
   else none : Option (Value × After p₀))).orElse fun _ =>
  match hr : restOfLineAt? false p with
  | some t =>
    have hle : p ≤ commentLinesAt t := Std.le_trans (le_of_restOfLineAt? hr) (le_commentLinesAt t)
    blockLines n out d p₀ (commentLinesAt t) (Std.le_trans hp hle)
  | none => none
termination_by (p.rest.length, 2)
decreasing_by exact lex_right (rest_length_le hle) (by decide)

/-- `BlockLines n out` at `p`, within depth `d`: the value and where it stops. -/
def blockLines (n : Int) (out : Bool) (d : Nat) (p₀ p : s.Pos) (hp : p₀ ≤ p) : Option (Value × After p₀) :=
  ((match hq : linePrefixAt? (n + 1) p with
    | some q =>
      match hn : next? q with
      | some (c, t) =>
        if c = '|' then
          match hl : literalAt? n t with
          | some (text, r) => some (.string text, ⟨r, Std.le_trans hp (Std.le_trans (le_of_linePrefixAt? hq)
              (Std.le_trans (Std.le_of_lt (lt_of_next? hn)) (le_of_literalAt? hl)))⟩)
          | none => none
        else none
      | none => none
    | none => none : Option (Value × After p₀))).orElse fun _ =>
  ((if seqStartAt (spacesAt p) = true ∧ n + (if out then 0 else 1) ≤ (indentAt p : Int) ∧ d ≠ 0 then
     have hle : p ≤ spacesAt p := le_spacesAt p
     (seqFrom (indentAt p) (d - 1) p₀ (spacesAt p) (Std.le_trans hp hle) []).map fun x => (.array x.1.toArray, x.2)
   else none : Option (Value × After p₀))).orElse fun _ =>
  ((if n + 1 ≤ (indentAt p : Int) ∧ d ≠ 0 then
     have hle : p ≤ spacesAt p := le_spacesAt p
     (mapFrom (indentAt p) (d - 1) p₀ (spacesAt p) (Std.le_trans hp hle) []).bind fun x =>
       (table? x.1).map fun v => (v, x.2)
   else none : Option (Value × After p₀))).orElse fun _ =>
  ((match hq : linePrefixAt? (n + 1) p with
   | some t =>
     have hle : p ≤ t := le_of_linePrefixAt? hq
     match flowNode (n + 1) false d p₀ t (Std.le_trans hp hle) with
     | some (v, ⟨u, hu⟩) =>
       match hr : restOfLineAt? false u with
       | some w => some (v, ⟨commentLinesAt w, Std.le_trans hu (Std.le_trans (le_of_restOfLineAt? hr)
           (le_commentLinesAt w))⟩)
       | none => none
     | none => none
   | none => none : Option (Value × After p₀))).orElse fun _ =>
  if p = s.endPos ∨
      ((indentAt p : Int) ≤ n ∧ ¬(out = true ∧ (indentAt p : Int) = n ∧ seqStartAt (spacesAt p) = true))
  then some (.null, ⟨p, hp⟩) else none
termination_by (p.rest.length, 1)
decreasing_by all_goals exact lex_right (rest_length_le hle) (by decide)

/-- `SeqFrom k` at `p`, within depth `d`, after the entries `acc`, reversed. -/
def seqFrom (k d : Nat) (p₀ p : s.Pos) (hp : p₀ ≤ p) (acc : List Value) : Option (List Value × After p₀) :=
  match hn : next? p with
  | some (c, t) =>
    have hlt : p < t := lt_of_next? hn
    if c = '-' then
      match seqEntry k d t t (Std.le_refl t) with
      | some (x, ⟨r, hr⟩) =>
        if indentAt r = k ∧ seqStartAt (dropAt r k) = true then
          have hlt' : p < dropAt r k := Std.lt_of_lt_of_le hlt (Std.le_trans hr (le_dropAt r k))
          seqFrom k d p₀ (dropAt r k) (Std.le_trans hp (Std.le_of_lt hlt')) (x :: acc)
        else some ((x :: acc).reverse, ⟨r, Std.le_trans hp (Std.le_of_lt (Std.lt_of_lt_of_le hlt hr))⟩)
      | none => none
    else none
  | none => none
termination_by (p.rest.length, 0)
decreasing_by
  · exact lex_left (rest_length_lt hlt)
  · exact lex_left (rest_length_lt hlt')

/-- `SeqEntry k` at `p`, within depth `d`: the value and where it stops. -/
def seqEntry (k d : Nat) (p₀ p : s.Pos) (hp : p₀ ≤ p) : Option (Value × After p₀) :=
  ((if h : 1 ≤ indentAt p ∧ seqStartAt (spacesAt p) = true ∧ d ≠ 0 then
     have hlt : p < spacesAt p := lt_spacesAt h.1
     (seqFrom (k + 1 + indentAt p) (d - 1) p₀ (spacesAt p) (Std.le_trans hp (Std.le_of_lt hlt)) []).map fun x =>
       (.array x.1.toArray, x.2)
   else none : Option (Value × After p₀))).orElse fun _ =>
  ((if h : 1 ≤ indentAt p ∧ d ≠ 0 then
     have hlt : p < spacesAt p := lt_spacesAt h.1
     (mapFrom (k + 1 + indentAt p) (d - 1) p₀ (spacesAt p) (Std.le_trans hp (Std.le_of_lt hlt)) []).bind fun x =>
       (table? x.1).map fun v => (v, x.2)
   else none : Option (Value × After p₀))).orElse fun _ =>
  blockAfter k false d p₀ p hp
termination_by (p.rest.length, 3)
decreasing_by
  · exact lex_left (rest_length_lt hlt)
  · exact lex_left (rest_length_lt hlt)
  · exact lex_right (Nat.le_refl _) (by decide)

/-- `MapFrom k` at `p`, within depth `d`, after the members `acc`, reversed. -/
def mapFrom (k d : Nat) (p₀ p : s.Pos) (hp : p₀ ≤ p) (acc : List (String × Value)) :
    Option (List (String × Value) × After p₀) :=
  match h : mapKeyAt? p with
  | some (key, u) =>
    have hlt : p < u := lt_of_mapKeyAt? h
    match blockAfter k true d u u (Std.le_refl u) with
    | some (v, ⟨r, hr⟩) =>
      match h' : lineAtAt k r with
      | some u' =>
        have hlt' : p < u' := Std.lt_of_lt_of_le hlt (Std.le_trans hr (le_of_lineAtAt? h'))
        mapFrom k d p₀ u' (Std.le_trans hp (Std.le_of_lt hlt')) ((key, v) :: acc)
      | none => some (((key, v) :: acc).reverse, ⟨r, Std.le_trans hp (Std.le_of_lt (Std.lt_of_lt_of_le hlt hr))⟩)
    | none => none
  | none => none
termination_by (p.rest.length, 0)
decreasing_by
  · exact lex_left (rest_length_lt hlt)
  · exact lex_left (rest_length_lt hlt')

end

/-- The value that `o` reads, if it leaves only blank and comment lines. -/
def finish {p₀ : s.Pos} (o : Option (Value × After p₀)) : Option Value :=
  o.bind fun x => if commentLinesAt x.2.1 = s.endPos then some x.1 else none

/-- `Document`, within depth `d`: the value of the document `doc`. -/
def document (d : Nat) (doc : Slice) : Option Value :=
  if markerAt doc.startPos then
    match matchAt? doc.startPos ['-', '-', '-'] with
    | some t => finish (blockAfter (-1) false d t t (Std.le_refl t))
    | none => none
  else if doc.startPos = doc.endPos then none
  else finish (blockLines (-1) false d doc.startPos doc.startPos (Std.le_refl _))

/-- `Ends` at `p`. -/
def endsAt (p : s.Pos) : Bool :=
  if p = s.endPos then true
  else
    match hm : matchAt? p ['.', '.', '.'] with
    | some t =>
      match hr : restOfLineAt? false t with
      | some r =>
        have hlt : p < commentLinesAt r := Std.lt_of_lt_of_le (lt_of_matchAt? hm (by simp))
          (Std.le_trans (le_of_restOfLineAt? hr) (le_commentLinesAt r))
        endsAt (commentLinesAt r)
      | none => false
    | none => false
termination_by p
decreasing_by exact hlt

/-- The position after the byte order mark at `p`, if there is one. -/
def bomAt (p : s.Pos) : s.Pos :=
  match next? p with
  | some (c, q) => if c = '\uFEFF' then q else p
  | none => p

/-- `Text`, within depth `d`, with the text's document from `body`, after its byte order mark and the blank and
comment lines before it, to `q`. -/
def textFrom (d : Nat) (body q : s.Pos) (h : body ≤ q) : Option Value :=
  if endsAt q then document d (s.slice body q h) else none

/-- `Text`, within depth `d`: the value of the text `t`. -/
def text (d : Nat) (t : Slice) : Option Value :=
  textFrom d (commentLinesAt (bomAt t.startPos)) (splitAt _) (le_splitAt _)

/-- Why `textFrom d body q h` refuses its text: an error at the byte offset of what it concerns. A document outside
the subset and one nested deeper than `d` share a message, since telling them apart would take reading without the
bound, which is there so that no text makes reading recurse deeper than it. -/
def refusalFrom (d : Nat) (body q : s.Pos) (h : body ≤ q) : ReadError :=
  if body = q then ⟨body.offset.byteIdx, "the text holds no document"⟩
  else if (document d (s.slice body q h)).isNone then
    ⟨body.offset.byteIdx, s!"the document is not in the subset of YAML that this reader reads, or nests deeper than {d}"⟩
  else ⟨q.offset.byteIdx, "the text goes on after its document"⟩

/-- Why `text d t` refuses the text `t`. -/
def refusal (d : Nat) (t : Slice) : ReadError :=
  refusalFrom d (commentLinesAt (bomAt t.startPos)) (splitAt _) (le_splitAt _)

/-- The value that the bytes `b` hold as a YAML text, read within depth `maxDepth`. -/
def read (maxDepth : Nat) (b : ByteArray) : Except ReadError Value :=
  readUtf8 b fun t =>
    match text maxDepth t.toSlice with
    | some v => .ok v
    | none => .error (refusal maxDepth t.toSlice)

end ExactJSON.YAML

end
