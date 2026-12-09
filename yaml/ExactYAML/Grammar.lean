module

public import ExactJSON.Rfc8259

/-!
The texts that `ExactJSON.YAML.read` reads, and the values they hold: a subset of YAML 1.2.2
(https://yaml.org/spec/1.2.2/) whose nodes are ExactJSON values. Numbers in brackets cite the specification's
productions. The relations follow its grammar, whose alternatives are ordered and whose repetitions are greedy, on
the subset; where an alternative is left out, the text is refused, not read by another.

In the subset: one document, with or without `---` and `...`, and comments; block mappings and sequences, compact
ones (`- a: 1`) among them; keys on one line that are strings, plain or quoted, at most 1024 characters; plain and
quoted scalars on one line, on the line of their indicator or after it; flow sequences and mappings across lines,
with a comma after their last entry allowed; literal block scalars (`|`) with chomping and indentation indicators;
plain scalars by the core schema (§10.3.2). Refused: directives, more documents, anchors, aliases, tags, `?` keys,
keys that are not strings, keys that repeat, empty keys and flow values, flow pairs in a sequence (`[a: b]`),
scalars over more than one line, folded block scalars (`>`), infinities and not-a-number, an indentation indicator at
the top, and a literal scalar whose last line ends the text without a line break, which processors read differently.
-/

@[expose] public section

namespace ExactJSON.YAML

/-! ### Characters (§5) -/

/-- c-printable ([1]): the characters of a YAML stream. -/
def printable (c : Char) : Bool :=
  let n := c.toNat
  n == 0x09 || n == 0x0A || n == 0x0D || (0x20 ≤ n && n ≤ 0x7E) || n == 0x85 || (0xA0 ≤ n && n ≤ 0xD7FF) ||
    (0xE000 ≤ n && n ≤ 0xFFFD) || 0x10000 ≤ n

/-- nb-json ([2]): the characters of a quoted scalar. -/
def jsonChar (c : Char) : Bool := c == '\t' || 0x20 ≤ c.toNat

/-- c-indicator ([22]). -/
def indicator (c : Char) : Bool :=
  ['-', '?', ':', ',', '[', ']', '{', '}', '#', '&', '*', '!', '|', '>', '\'', '"', '%', '@', '`'].contains c

/-- c-flow-indicator ([23]). -/
def flowIndicator (c : Char) : Bool := [',', '[', ']', '{', '}'].contains c

/-- b-char ([26]). -/
def breakChar (c : Char) : Bool := c == '\n' || c == '\r'

/-- nb-char ([27]): printable, not a line break, not a byte order mark. -/
def nbChar (c : Char) : Bool := printable c && !breakChar c && c != '\uFEFF'

/-- s-white ([33]). -/
def white (c : Char) : Bool := c == ' ' || c == '\t'

/-- ns-char ([34]). -/
def nsChar (c : Char) : Bool := nbChar c && !white c

/-- b-break ([28]) at the head of `s`, CR LF first: the rest after it. -/
def lineBreak? : List Char → Option (List Char)
  | '\r' :: '\n' :: r => some r
  | '\r' :: r => some r
  | '\n' :: r => some r
  | _ => none

/-- b-comment ([77]): a line break, or the end of the input. -/
def lineEnd? : List Char → Option (List Char)
  | [] => some []
  | s => lineBreak? s

/-- A line of `s`: its characters before its line break, and the rest after the break, if a break ends it. -/
def line (s : List Char) : List Char × Option (List Char) :=
  (s.takeWhile (!breakChar ·), lineBreak? (s.dropWhile (!breakChar ·)))

theorem lineBreak?_length {s r : List Char} (h : lineBreak? s = some r) : r.length < s.length := by
  unfold lineBreak? at h
  split at h <;> simp_all <;> omega

theorem line_length {s l r : List Char} (h : line s = (l, some r)) : r.length < s.length := by
  simp only [line, Prod.mk.injEq] at h
  have := lineBreak?_length h.2
  have := (List.dropWhile_suffix (l := s) (!breakChar ·)).length_le
  omega

theorem lineEnd?_length {s r : List Char} (h : lineEnd? s = some r) : r.length < s.length ∨ (s = [] ∧ r = []) := by
  unfold lineEnd? at h
  split at h
  · simp_all
  · exact .inl (lineBreak?_length h)

/-! ### Comments and separation (§6) -/

/-- The rest of the input after the white space, comment and line break that end a line: s-b-comment ([77]), or,
at the start of a line, where a comment needs no white space before it, l-comment ([78]). -/
def restOfLine? (sol : Bool) (s : List Char) : Option (List Char) :=
  match s.dropWhile white with
  | '#' :: u => if sol || s.head?.any white then lineEnd? (u.dropWhile nbChar) else none
  | t => lineEnd? t

theorem restOfLine?_length {sol : Bool} {s r : List Char} (h : restOfLine? sol s = some r) (hs : s ≠ []) :
    r.length < s.length := by
  unfold restOfLine? at h
  have hd := (List.dropWhile_suffix (l := s) white).length_le
  have hpos : 0 < s.length := List.length_pos_iff.mpr hs
  split at h
  · rename_i u hu
    split at h
    · rcases lineEnd?_length h with h' | ⟨-, rfl⟩
      · have := (List.dropWhile_suffix (l := u) nbChar).length_le
        rw [hu] at hd
        simp only [List.length_cons] at hd
        omega
      · simpa using hpos
    · cases h
  · rcases lineEnd?_length h with h' | ⟨-, rfl⟩
    · omega
    · simpa using hpos

/-- l-comment* ([78]) from the start of a line: the input after its blank and comment lines. -/
def commentLines (s : List Char) : List Char :=
  match s with
  | [] => []
  | c :: t =>
    match _h : restOfLine? true (c :: t) with
    | some r => commentLines r
    | none => c :: t
termination_by s.length
decreasing_by exact restOfLine?_length _h (List.cons_ne_nil c t)

/-- The number of spaces that start `s`. -/
def indentOf (s : List Char) : Nat := (s.takeWhile (· == ' ')).length

/-- s-flow-line-prefix(n) ([69]) at the start of a line: at least n spaces, then any white space. -/
def linePrefix? (n : Int) (s : List Char) : Option (List Char) :=
  if n ≤ indentOf s then some (s.dropWhile white) else none

/-- s-separate-lines(n) ([81]) after a character of a line: white space on the line, or the end of the line, the
blank and comment lines after it, and the next line's prefix of at least n spaces. -/
def separate? (n : Int) (s : List Char) : Option (List Char) :=
  match restOfLine? false s with
  | some r => linePrefix? n (commentLines r)
  | none => if s.head?.any white then some (s.dropWhile white) else none

/-- s-separate(n,c)? ([80]): after the separation, if there is one. -/
def sep (n : Int) (s : List Char) : List Char := (separate? n s).getD s

/-! ### Scalars (§7.3, §8.1) -/

/-- ns-plain-safe(c) ([129]): an ns-char, but not a flow indicator in a flow collection. -/
def plainSafe (inFlow : Bool) (c : Char) : Bool := nsChar c && !(inFlow && flowIndicator c)

/-- ns-plain-first(c) ([126]) at the head of `s`. -/
def plainFirst (inFlow : Bool) : List Char → Bool
  | c :: r => (nsChar c && !indicator c) || ((c == '?' || c == ':' || c == '-') && r.head?.any (plainSafe inFlow))
  | [] => false

/-- nb-ns-plain-in-line(c) ([132]) after a character of a plain scalar: each run of white space and ns-plain-char
([130]) after it, where `#` follows a character and `:` precedes a safe one; and the rest. -/
def plainRest (inFlow : Bool) (s : List Char) : List Char × List Char :=
  match _h : s.dropWhile white with
  | c :: u =>
    if (plainSafe inFlow c && c != ':' && c != '#') || (c == '#' && !s.head?.any white) ||
        (c == ':' && u.head?.any (plainSafe inFlow)) then
      (s.takeWhile white ++ c :: (plainRest inFlow u).1, (plainRest inFlow u).2)
    else ([], s)
  | [] => ([], s)
termination_by s.length
decreasing_by
  all_goals
    have := (List.dropWhile_suffix (l := s) white).length_le
    rw [_h] at this
    simp at this
    omega

/-- ns-plain-one-line(c) ([133]) at the head of `s`: its text and the rest; `inFlow` in a flow collection
(FLOW-IN), else in block context or a block key (FLOW-OUT, BLOCK-KEY). -/
def plain? (inFlow : Bool) : List Char → Option (List Char × List Char)
  | c :: s => if plainFirst inFlow (c :: s) then some (c :: (plainRest inFlow s).1, (plainRest inFlow s).2) else none
  | [] => none

/-- nb-single-one-line ([119]) and the closing quote after an opening one: the text, where `''` is a quote, and
the rest. -/
def singleQuoted? : List Char → Option (List Char × List Char)
  | '\'' :: '\'' :: r => (singleQuoted? r).map fun p => ('\'' :: p.1, p.2)
  | '\'' :: r => some ([], r)
  | c :: r => if jsonChar c then (singleQuoted? r).map fun p => (c :: p.1, p.2) else none
  | [] => none

/-- The character that the escape `\e` of a double-quoted scalar stands for (c-ns-esc-char, [42]–[59]), but for
`\x`, `\u` and `\U`, which give a code point in hexadecimal. -/
def escape? : Char → Option Char
  | '0' => some '\x00'
  | 'a' => some '\x07'
  | 'b' => some '\x08'
  | 't' => some '\t'
  | '\t' => some '\t'
  | 'n' => some '\n'
  | 'v' => some '\x0b'
  | 'f' => some '\x0c'
  | 'r' => some '\r'
  | 'e' => some '\x1b'
  | ' ' => some ' '
  | '"' => some '"'
  | '/' => some '/'
  | '\\' => some '\\'
  | 'N' => some '\x85'
  | '_' => some '\xa0'
  | 'L' => some '\u2028'
  | 'P' => some '\u2029'
  | _ => none

/-- A character before the text and rest that `r` gives. -/
def consText (c : Char) (r : Option (List Char × List Char)) : Option (List Char × List Char) :=
  r.map fun p => (c :: p.1, p.2)

/-- nb-double-one-line ([116]) and the closing quote after an opening one: the text, with its escapes ([42]–[62]),
a pair of `\u` escapes of surrogates as the character they encode, as in JSON, and the rest. -/
def doubleQuoted? : List Char → Option (List Char × List Char)
  | '"' :: r => some ([], r)
  | '\\' :: 'x' :: a :: b :: r =>
    match Rfc8259.hexValue? a, Rfc8259.hexValue? b with
    | some x, some y => consText (Char.ofNat (x * 16 + y)) (doubleQuoted? r)
    | _, _ => none
  | '\\' :: 'u' :: a :: b :: c :: d :: r =>
    match Rfc8259.hex4? a b c d with
    | some u =>
      if u < 0xD800 ∨ 0xE000 ≤ u then consText (Char.ofNat u) (doubleQuoted? r)
      else if u < 0xDC00 then
        match r with
        | '\\' :: 'u' :: e :: f :: g :: h :: r' =>
          match Rfc8259.hex4? e f g h with
          | some l =>
            if 0xDC00 ≤ l ∧ l < 0xE000 then
              consText (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (l - 0xDC00))) (doubleQuoted? r')
            else none
          | none => none
        | _ => none
      else none
    | none => none
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r =>
    match Rfc8259.hex4? a b c d, Rfc8259.hex4? e f g h with
    | some x, some y =>
      if x * 0x10000 + y < 0xD800 ∨ (0xE000 ≤ x * 0x10000 + y ∧ x * 0x10000 + y ≤ 0x10FFFF) then
        consText (Char.ofNat (x * 0x10000 + y)) (doubleQuoted? r)
      else none
    | _, _ => none
  | '\\' :: e :: r =>
    match escape? e with
    | some c => consText c (doubleQuoted? r)
    | none => none
  | c :: r => if jsonChar c && c != '\\' then consText c (doubleQuoted? r) else none
  | [] => none

/-- A quoted scalar on one line at the head of `s` ([120] c-single-quoted, [109] c-double-quoted): its text and
the rest. -/
def quoted? : List Char → Option (List Char × List Char)
  | '\'' :: s => singleQuoted? s
  | '"' :: s => doubleQuoted? s
  | _ => none

/-- `[-+]?`: whether a minus sign starts `s`, and the rest after the sign. -/
def sign : List Char → Bool × List Char
  | '-' :: r => (true, r)
  | '+' :: r => (false, r)
  | r => (false, r)

/-- `([eE][-+]?[0-9]+)?`: the exponent of a number, if any; none when `s` is not one. -/
def exponent? : List Char → Option (Option Int)
  | [] => some none
  | e :: r =>
    if (e == 'e' || e == 'E') && !(sign r).2.isEmpty && (sign r).2.all Char.isDigit then
      some (some (if (sign r).1 then -(Rfc8259.digitsValue (sign r).2 : Int) else Rfc8259.digitsValue (sign r).2))
    else none

/-- A number of the core schema in base 10, `[-+]?(\.[0-9]+|[0-9]+(\.[0-9]*)?)([eE][-+]?[0-9]+)?`, the value
that `Rfc8259.numberOf` gives it, an integer when it has no fraction or exponent; none when `t` is not one. -/
def decimal? (t : List Char) : Option Value :=
  let whole := (sign t).2.takeWhile Char.isDigit
  match (sign t).2.drop whole.length with
  | '.' :: r =>
    let fraction := r.takeWhile Char.isDigit
    if whole.isEmpty && fraction.isEmpty then none
    else (exponent? (r.drop fraction.length)).map (Rfc8259.numberOf (sign t).1 whole (some fraction))
  | r => if whole.isEmpty then none else (exponent? r).map (Rfc8259.numberOf (sign t).1 whole none)

/-- The value of digits in base 8 or 16; none when one is not a digit of the base. -/
def digitsIn (base : Nat) (ds : List Char) : Option Nat :=
  ds.foldlM (fun n c => (Rfc8259.hexValue? c).bind fun d => if d < base then some (n * base + d) else none) 0

/-- An integer of the core schema in base 8, `0o[0-7]+`, or 16, `0x[0-9a-fA-F]+`; none when `t` is not one. -/
def based? : List Char → Option Value
  | '0' :: 'o' :: d :: ds => (digitsIn 8 (d :: ds)).map fun n => .integer n
  | '0' :: 'x' :: d :: ds => (digitsIn 16 (d :: ds)).map fun n => .integer n
  | _ => none

/-- `[-+]?(\.inf|\.Inf|\.INF)` and `\.nan|\.NaN|\.NAN`: the core schema's infinities and not-a-number. -/
def special (t : List Char) : Bool :=
  [['.', 'i', 'n', 'f'], ['.', 'I', 'n', 'f'], ['.', 'I', 'N', 'F']].contains (sign t).2 ||
    [['.', 'n', 'a', 'n'], ['.', 'N', 'a', 'N'], ['.', 'N', 'A', 'N']].contains t

/-- The value of a plain scalar by the core schema's tag resolution (§10.3.2): null, a boolean, an integer in base
8, 10 or 16, a number in base 10, and else a string; none for an infinity or not-a-number, which no value holds. -/
def resolve (t : List Char) : Option Value :=
  if [['~'], ['n', 'u', 'l', 'l'], ['N', 'u', 'l', 'l'], ['N', 'U', 'L', 'L']].contains t then some .null
  else if [['t', 'r', 'u', 'e'], ['T', 'r', 'u', 'e'], ['T', 'R', 'U', 'E']].contains t then some (.boolean true)
  else if [['f', 'a', 'l', 's', 'e'], ['F', 'a', 'l', 's', 'e'], ['F', 'A', 'L', 'S', 'E']].contains t then
    some (.boolean false)
  else if special t then none
  else some (((based? t).or (decimal? t)).getD (.string (String.ofList t)))

/-- Block chomping ([164]). -/
inductive Chomping where
  | strip
  | clip
  | keep

/-- c-b-block-header ([162]) after `|`: an indentation indicator ([163], a digit 1 to 9) and a chomping indicator
([164]), in either order, each optional; and the rest. -/
def header (s : List Char) : Option Nat × Chomping × List Char :=
  let digit : List Char → Option Nat × List Char
    | c :: r => if '1' ≤ c ∧ c ≤ '9' then (some (c.toNat - 48), r) else (none, c :: r)
    | [] => (none, [])
  let chomping : List Char → Chomping × List Char
    | '-' :: r => (.strip, r)
    | '+' :: r => (.keep, r)
    | r => (.clip, r)
  match digit s with
  | (some m, r) => (some m, (chomping r).1, (chomping r).2)
  | (none, r) => ((digit (chomping r).2).1, (chomping r).1, (digit (chomping r).2).2)

/-- The content indentation that a literal scalar of a node at indentation n detects (§8.1.1.1), from the start of
the line after its header: the spaces that start its first line that is not only spaces, when more than n; else, or
when no such line follows, the most spaces of a line before, and at least n + 1; none when a line before has more
spaces than that first line. `most` is the most spaces of the lines so far. -/
def detect (n : Int) (s : List Char) (most : Nat) : Option Nat :=
  match h : line s with
  | (l, some r) =>
    if l.all (· == ' ') then detect n r (max most l.length)
    else if n < indentOf l then (if most ≤ indentOf l then some (indentOf l) else none)
    else some (max (n + 1).toNat most)
  | (l, none) =>
    if !l.all (· == ' ') && n < indentOf l then (if most ≤ indentOf l then some (indentOf l) else none)
    else some (max (n + 1).toNat most)
termination_by s.length
decreasing_by exact line_length h

/-- The lines of a literal scalar's content at indentation `ind` from the start of a line ([173]
l-literal-content, [171] l-nb-literal-text, [172] b-nb-literal-next, [167] l-chomped-empty): the text that keeping
gives, each line of more than `ind` characters, `ind` spaces first, without them and with a line feed, and each line
of at most `ind` spaces as a line feed; whether there is a line of the first kind; and the rest. None when such a
line ends the input without a line break. -/
def literalLines (ind : Nat) (s : List Char) : Option (List Char × Bool × List Char) :=
  match _h : line s with
  | (l, some r) =>
    if l.length ≤ ind ∧ l.all (· == ' ') then (literalLines ind r).map fun p => ('\n' :: p.1, p.2.1, p.2.2)
    else if ind < l.length ∧ (l.take ind).all (· == ' ') ∧ l.all nbChar then
      (literalLines ind r).map fun p => (l.drop ind ++ '\n' :: p.1, true, p.2.2)
    else some ([], false, s)
  | (l, none) =>
    if l ≠ [] ∧ ((l.length ≤ ind ∧ l.all (· == ' ')) ∨ (ind < l.length ∧ (l.take ind).all (· == ' ') ∧ l.all nbChar))
    then none
    else some ([], false, s)
termination_by s.length
decreasing_by all_goals exact line_length _h

/-- The text that chomping gives ([165]–[169]) from the text that keeping gives: strip drops its final line feeds,
and clip keeps one of them after a line of text. -/
def chomp (c : Chomping) (kept : List Char) (text : Bool) : List Char :=
  match c with
  | .strip => (kept.reverse.dropWhile (· == '\n')).reverse
  | .clip => (kept.reverse.dropWhile (· == '\n')).reverse ++ (if text then ['\n'] else [])
  | .keep => kept

/-- l-trail-comments(ind) ([175]) after a literal scalar's content, if any: a comment line indented less than
`ind`, with only spaces before its `#`, and the blank and comment lines after it. -/
def trail (ind : Nat) (s : List Char) : List Char :=
  if indentOf s < ind ∧ (s.drop (indentOf s)).head? = some '#' then
    match restOfLine? true s with
    | some r => commentLines r
    | none => s
  else s

/-- c-l+literal(n) ([170]) after its `|`: its header on a line of its own, then its content at the indentation that
the indentation indicator gives from n, but not at the top, where n is -1 and processors differ, or else that its
content detects; its text and the rest. -/
def literal? (n : Int) (s : List Char) : Option (String × List Char) := do
  let u ← restOfLine? false (header s).2.2
  let ind ← match (header s).1 with
    | some m => if 0 ≤ n then some (n.toNat + m) else none
    | none => detect n u 0
  let lines ← literalLines ind u
  return (String.ofList (chomp (header s).2.1 lines.1 lines.2.1), trail ind lines.2.2)

/-! ### Nodes (§7, §8) -/

/-- `---` or `...` followed by white space, a line break, or the end at the head of `s`: c-forbidden ([206]) when
`s` starts a line. -/
def marker : List Char → Bool
  | a :: b :: c :: r =>
    ((a == '-' && b == '-' && c == '-') || (a == '.' && b == '.' && c == '.')) && r.head?.all fun c => white c || breakChar c
  | _ => false

/-- The `-` of c-l-block-seq-entry ([184]) at the head of `s`: not followed by an ns-char. -/
def seqStart : List Char → Bool
  | '-' :: r => !r.head?.any nsChar
  | _ => false

/-- The rest of a line that starts `s` indented exactly k spaces with an ns-char after them. -/
def lineAt (k : Nat) (s : List Char) : Option (List Char) :=
  if indentOf s = k ∧ (s.drop k).head?.any nsChar then some (s.drop k) else none

/-- An implicit key of a block mapping ([193] ns-s-block-map-implicit-key) on one line at the head of `s` that is a
string: a quoted scalar, or a plain one (BLOCK-KEY) that resolves to a string; the string and the rest. -/
def blockKey? (s : List Char) : Option (String × List Char) :=
  match quoted? s, plain? false s with
  | some (t, r), _ => some (String.ofList t, r)
  | none, some (t, r) =>
    match resolve t with
    | some (.string k) => some (k, r)
    | _ => none
  | none, none => none

mutual

/-- ns-flow-node(n,c) ([161]) at the head of `s` in the subset, at indentation n: a plain scalar on one line, as the
core schema resolves it, a quoted scalar on one line, or a flow sequence ([137]) or mapping ([140]); `inFlow` in a
flow collection (FLOW-IN), else in block context (FLOW-OUT). -/
inductive FlowNode : Int → Bool → List Char → Value → List Char → Prop
  | plain {n : Int} {inFlow : Bool} {s t r : List Char} {v : Value} :
      plain? inFlow s = some (t, r) → resolve t = some v → FlowNode n inFlow s v r
  | quoted {n : Int} {inFlow : Bool} {s t r : List Char} :
      quoted? s = some (t, r) → FlowNode n inFlow s (.string (String.ofList t)) r
  | emptySequence {n : Int} {inFlow : Bool} {s r : List Char} :
      sep n s = ']' :: r → FlowNode n inFlow ('[' :: s) (.array #[]) r
  | sequence {n : Int} {inFlow : Bool} {s r : List Char} {xs : List Value} :
      FlowEntries n (sep n s) xs r → FlowNode n inFlow ('[' :: s) (.array xs.toArray) r
  | emptyMapping {n : Int} {inFlow : Bool} {s r : List Char} :
      sep n s = '}' :: r → FlowNode n inFlow ('{' :: s) (.table #[]) r
  | mapping {n : Int} {inFlow : Bool} {s r : List Char} {ms sorted : List (String × Value)} :
      FlowPairs n (sep n s) ms r → sorted.Perm ms → (sorted.map (·.1)).Pairwise (· < ·) →
      FlowNode n inFlow ('{' :: s) (.table sorted.toArray) r

/-- ns-s-flow-seq-entries(n,c) ([138]) and the `]` after them: flow nodes separated by commas, and a comma after
the last one allowed. -/
inductive FlowEntries : Int → List Char → List Value → List Char → Prop
  | last {n : Int} {s t r : List Char} {x : Value} :
      FlowNode n true s x t → sep n t = ']' :: r → FlowEntries n s [x] r
  | trailing {n : Int} {s t u r : List Char} {x : Value} :
      FlowNode n true s x t → sep n t = ',' :: u → sep n u = ']' :: r → FlowEntries n s [x] r
  | cons {n : Int} {s t u r : List Char} {x : Value} {xs : List Value} :
      FlowNode n true s x t → sep n t = ',' :: u → FlowEntries n (sep n u) xs r → FlowEntries n s (x :: xs) r

/-- ns-s-flow-map-entries(n,c) ([141]) and the `}` after them: entries separated by commas, and a comma after the
last one allowed. -/
inductive FlowPairs : Int → List Char → List (String × Value) → List Char → Prop
  | last {n : Int} {s t r : List Char} {m : String × Value} :
      FlowPair n s m t → sep n t = '}' :: r → FlowPairs n s [m] r
  | trailing {n : Int} {s t u r : List Char} {m : String × Value} :
      FlowPair n s m t → sep n t = ',' :: u → sep n u = '}' :: r → FlowPairs n s [m] r
  | cons {n : Int} {s t u r : List Char} {m : String × Value} {ms : List (String × Value)} :
      FlowPair n s m t → sep n t = ',' :: u → FlowPairs n (sep n u) ms r → FlowPairs n s (m :: ms) r

/-- ns-flow-map-implicit-entry(n,c) ([144]) in the subset: a key on one line that is a string, `:`, and a value. A
plain key ([145] ns-flow-map-yaml-key-entry) needs a `:` not followed by a safe character, then separation, before
its value ([147]); a quoted one ([148] c-ns-flow-map-json-key-entry) allows its value next to the `:` ([149]). -/
inductive FlowPair : Int → List Char → String × Value → List Char → Prop
  | plain {n : Int} {s t u w x r : List Char} {k : String} {v : Value} :
      plain? true s = some (t, u) → resolve t = some (.string k) → sep n u = ':' :: w →
      w.head?.any (plainSafe true) = false → separate? n w = some x → FlowNode n true x v r → FlowPair n s (k, v) r
  | quoted {n : Int} {s t u w r : List Char} {v : Value} :
      quoted? s = some (t, u) → sep n u = ':' :: w → FlowNode n true (sep n w) v r →
      FlowPair n s (String.ofList t, v) r

/-- The node after the indicator that starts it ([196] s-l+block-node, and the e-node of [185], [194] and [208]):
the `:` of a block mapping entry at indentation n (`out`, BLOCK-OUT), the `-` of a sequence entry at column n, or
`---`, at n = -1; `s` is the rest of the indicator's line. The node is on that line, after white space, a literal
scalar ([170]) or a flow node ([197] s-l+flow-in-block), or else on the lines after it. -/
inductive BlockAfter : Int → Bool → List Char → Value → List Char → Prop
  | literal {n : Int} {out : Bool} {s t r : List Char} {text : String} :
      s.head?.any white = true → s.dropWhile white = '|' :: t → literal? n t = some (text, r) →
      BlockAfter n out s (.string text) r
  | flow {n : Int} {out : Bool} {s t u : List Char} {v : Value} :
      s.head?.any white = true → FlowNode (n + 1) false (s.dropWhile white) v t → restOfLine? false t = some u →
      BlockAfter n out s v (commentLines u)
  | lines {n : Int} {out : Bool} {s t r : List Char} {v : Value} :
      restOfLine? false s = some t → BlockLines n out (commentLines t) v r → BlockAfter n out s v r

/-- The node of a block indicator whose line ends after it, from the start of the next line that is not blank or a
comment: a literal scalar or flow node on that line, indented more than n; a block sequence ([201] seq-space) on it,
indented more than n, or exactly n in BLOCK-OUT; a block mapping ([187]) on it, indented more than n; or else, when
it is not indented more than n or there is none, the empty node, null. -/
inductive BlockLines : Int → Bool → List Char → Value → List Char → Prop
  | literal {n : Int} {out : Bool} {s t r : List Char} {text : String} :
      linePrefix? (n + 1) s = some ('|' :: t) → literal? n t = some (text, r) → BlockLines n out s (.string text) r
  | sequence {n : Int} {out : Bool} {s r : List Char} {xs : List Value} :
      seqStart (s.drop (indentOf s)) = true → n + (if out then 0 else 1) ≤ indentOf s →
      SeqFrom (indentOf s) (s.drop (indentOf s)) xs r → BlockLines n out s (.array xs.toArray) r
  | mapping {n : Int} {out : Bool} {s r : List Char} {ms sorted : List (String × Value)} :
      n + 1 ≤ indentOf s → MapFrom (indentOf s) (s.drop (indentOf s)) ms r → sorted.Perm ms →
      (sorted.map (·.1)).Pairwise (· < ·) → BlockLines n out s (.table sorted.toArray) r
  | flow {n : Int} {out : Bool} {s t u w : List Char} {v : Value} :
      linePrefix? (n + 1) s = some t → FlowNode (n + 1) false t v u → restOfLine? false u = some w →
      BlockLines n out s v (commentLines w)
  | empty {n : Int} {out : Bool} {s : List Char} :
      (s = [] ∨ (indentOf s : Int) ≤ n ∧ ¬(out = true ∧ (indentOf s : Int) = n ∧ seqStart (s.drop (indentOf s)) = true)) →
      BlockLines n out s .null s

/-- A block sequence at column k from its first `-` ([183] l+block-sequence, [186] ns-l-compact-sequence): its
entries ([184]), each after a `-` that starts a line indented exactly k but the first. -/
inductive SeqFrom : Nat → List Char → List Value → List Char → Prop
  | last {k : Nat} {s r : List Char} {x : Value} :
      SeqEntry k s x r → ¬(indentOf r = k ∧ seqStart (r.drop k) = true) → SeqFrom k ('-' :: s) [x] r
  | cons {k : Nat} {s r r' : List Char} {x : Value} {xs : List Value} :
      SeqEntry k s x r → indentOf r = k → seqStart (r.drop k) = true → SeqFrom k (r.drop k) xs r' →
      SeqFrom k ('-' :: s) (x :: xs) r'

/-- The node of a block sequence entry after its `-` at column k ([185] s-l+block-indented): a compact sequence
([186]) or mapping ([195]) after spaces on the line, or the node after the indicator. -/
inductive SeqEntry : Nat → List Char → Value → List Char → Prop
  | sequence {k : Nat} {s r : List Char} {xs : List Value} :
      1 ≤ indentOf s → seqStart (s.drop (indentOf s)) = true → SeqFrom (k + 1 + indentOf s) (s.drop (indentOf s)) xs r →
      SeqEntry k s (.array xs.toArray) r
  | mapping {k : Nat} {s r : List Char} {ms sorted : List (String × Value)} :
      1 ≤ indentOf s → MapFrom (k + 1 + indentOf s) (s.drop (indentOf s)) ms r → sorted.Perm ms →
      (sorted.map (·.1)).Pairwise (· < ·) → SeqEntry k s (.table sorted.toArray) r
  | node {k : Nat} {s r : List Char} {v : Value} : BlockAfter k false s v r → SeqEntry k s v r

/-- A block mapping at indentation k from its first key ([187] l+block-mapping, [195] ns-l-compact-mapping): its
entries, each at the start of a line indented exactly k but the first, while the next line is. -/
inductive MapFrom : Nat → List Char → List (String × Value) → List Char → Prop
  | last {k : Nat} {s r : List Char} {m : String × Value} : MapEntry k s m r → lineAt k r = none → MapFrom k s [m] r
  | cons {k : Nat} {s r u r' : List Char} {m : String × Value} {ms : List (String × Value)} :
      MapEntry k s m r → lineAt k r = some u → MapFrom k u ms r' → MapFrom k s (m :: ms) r'

/-- A block mapping entry at indentation k ([192] ns-l-block-map-implicit-entry): a key on one line that is a
string, of at most 1024 characters with the white space after it ([154]), `:`, and the node after it ([194]). -/
inductive MapEntry : Nat → List Char → String × Value → List Char → Prop
  | mk {k : Nat} {s t u r : List Char} {key : String} {v : Value} :
      blockKey? s = some (key, t) → t.dropWhile white = ':' :: u → s.length - (':' :: u).length ≤ 1024 →
      BlockAfter k true u v r → MapEntry k s (key, v) r

end

/-! ### Documents (§9) -/

/-- The input up to the first line, after its first, that starts with a marker ([206] c-forbidden), and the rest
from that line. -/
def splitDocument (s : List Char) : List Char × List Char :=
  match _h : line s with
  | (_, some r) =>
    if marker r then (s.take (s.length - r.length), r)
    else ((s.take (s.length - r.length)) ++ (splitDocument r).1, (splitDocument r).2)
  | (_, none) => (s, [])
termination_by s.length
decreasing_by all_goals exact line_length _h

/-- One document and the blank and comment lines after it: after `---` and white space, a line break or the end,
the node after the indicator ([208] l-explicit-document); else, from a line that does not start with a marker, a
block node at indentation -1 ([207] l-bare-document). -/
inductive Document : List Char → Value → Prop
  | explicit {s r : List Char} {v : Value} :
      marker ('-' :: '-' :: '-' :: s) = true → BlockAfter (-1) false s v r → commentLines r = [] →
      Document ('-' :: '-' :: '-' :: s) v
  | bare {s r : List Char} {v : Value} :
      s ≠ [] → marker s = false → BlockLines (-1) false s v r → commentLines r = [] → Document s v

/-- What may follow the document: `...`, the rest of its line and the blank and comment lines after it
([205] l-document-suffix), any number of times. -/
inductive Ends : List Char → Prop
  | done : Ends []
  | suffix {t r : List Char} : restOfLine? false t = some r → Ends (commentLines r) → Ends ('.' :: '.' :: '.' :: t)

/-- A YAML text of one document ([211] l-yaml-stream) that holds `v`: a byte order mark, blank and comment lines
([202] l-document-prefix), the document, which a line that starts with a marker ends, and what may follow it. -/
def Text (cs : List Char) (v : Value) : Prop :=
  Document (splitDocument (commentLines (match cs with | '\uFEFF' :: t => t | t => t))).1 v ∧
    Ends (splitDocument (commentLines (match cs with | '\uFEFF' :: t => t | t => t))).2

/-- The bytes are UTF-8, and their text holds `v` as YAML. -/
def Holds (b : ByteArray) (v : Value) : Prop := ∃ s, String.fromUTF8? b = some s ∧ Text s.toList v

end ExactJSON.YAML

end
