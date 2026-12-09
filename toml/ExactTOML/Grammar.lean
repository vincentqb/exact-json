module

public import ExactJSON.Rfc8259
public import ExactJSON.Calendar

/-!
The texts that `ExactJSON.TOML.read` reads, and the values they hold: TOML 1.1.0 (https://toml.io/en/v1.1.0).
Names in brackets cite the rules of its ABNF (https://github.com/toml-lang/toml/blob/1.1.0/toml.abnf). A function
reads a rule at the head of the input, each repetition in it taking all that it can, which the ABNF allows, as nothing
that may follow a rule continues it; the relations follow the rules' alternatives; and `build` makes the table that
the expressions define, by the rules of the specification's text on keys and tables.

A TOML text holds a table. A string is read as a string; an integer as an integer, of any size; a float as the
decimal number it writes, exactly; a boolean as a boolean; an offset date-time, a local date-time, a local date or a
local time as the string that `DateTime.text` writes for it, a fraction of a second cut after nine digits; an array
as an array; and a table, inline or not, as a table, its members sorted by key. A newline in a multi-line string is
read as a line feed. Refused: the floats `inf` and `nan`, which no value holds; a byte order mark, which the ABNF
does not allow; and a dotted key that extends a table that a header made for a table under it (`[a.b.c]`, then
`b.d = 1` under `[a]`), as that table's key/value pairs are then not all defined under one header.
-/

@[expose] public section

namespace ExactJSON.TOML

/-! ### White space, newlines and comments -/

/-- wschar: a space or a tab. -/
def wschar (c : Char) : Bool := c == ' ' || c == '\t'

/-- ws: the input after the white space that starts it. -/
def ws (s : List Char) : List Char := s.dropWhile wschar

/-- newline at the head of `s`, LF or CR LF: the rest after it. -/
def newline? : List Char → Option (List Char)
  | '\n' :: r => some r
  | '\r' :: '\n' :: r => some r
  | _ => none

/-- non-eol: a tab, a character from U+0020 to U+007E, or one from U+0080 on. -/
def nonEol (c : Char) : Bool := c == '\t' || (0x20 ≤ c.toNat && c.toNat ≤ 0x7E) || 0x80 ≤ c.toNat

/-- comment at the head of `s`: `#` and the non-eol characters after it; the rest after them. -/
def comment? : List Char → Option (List Char)
  | '#' :: r => some (r.dropWhile nonEol)
  | _ => none

/-- The end of an expression ([expression]): white space, a comment if there is one, and a newline or the end of the
input; the rest after the newline. -/
def endOfLine? (s : List Char) : Option (List Char) :=
  match (comment? (ws s)).getD (ws s) with
  | [] => some []
  | t => newline? t

theorem newline?_length {s r : List Char} (h : newline? s = some r) : r.length < s.length := by
  unfold newline? at h
  split at h <;> simp_all <;> omega

theorem comment?_length {s r : List Char} (h : comment? s = some r) : r.length < s.length := by
  unfold comment? at h
  split at h
  · rename_i t
    simp only [Option.some.injEq] at h
    subst h
    have := (List.dropWhile_suffix (l := t) nonEol).length_le
    simp only [List.length_cons]
    omega
  · cases h

/-- ws-comment-newline: the input after the white space, the newlines, and the comments each with the newline after
it, that start it. -/
def wscn (s : List Char) : List Char :=
  match s with
  | [] => []
  | c :: t =>
    if wschar c then wscn t
    else
      match _h : newline? (c :: t) with
      | some r => wscn r
      | none =>
        match _h' : (comment? (c :: t)).bind newline? with
        | some r => wscn r
        | none => c :: t
termination_by s.length
decreasing_by
  · simp
  · exact newline?_length _h
  · obtain ⟨u, hu, hr⟩ := Option.bind_eq_some_iff.mp _h'
    have := comment?_length hu
    have := newline?_length hr
    omega

/-! ### Strings -/

/-- The character that a backslash and `c` stand for (escape-seq-char), but for `x`, `u` and `U`, which give a code
point in hexadecimal. -/
def escape? : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | 'b' => some '\x08'
  | 'e' => some '\x1b'
  | 'f' => some '\x0c'
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

/-- The character whose code point the hexadecimal digits `ds` write, either case (HEXDIG), when it is a Unicode
scalar value. -/
def codePoint? (ds : List Char) : Option Char := do
  let n ← ds.foldlM (fun n c => (Rfc8259.hexValue? c).map (n * 16 + ·)) 0
  if n < 0xD800 ∨ (0xE000 ≤ n ∧ n ≤ 0x10FFFF) then some (Char.ofNat n) else none

/-- basic-unescaped: white space, `!`, and the characters from U+0023 on but `\` and U+007F. -/
def basicUnescaped (c : Char) : Bool :=
  wschar c || c.toNat == 0x21 || (0x23 ≤ c.toNat && c.toNat ≤ 0x5B) || (0x5D ≤ c.toNat && c.toNat ≤ 0x7E) ||
    0x80 ≤ c.toNat

/-- literal-char: a tab, and the characters from U+0020 on but `'` and U+007F. -/
def literalChar (c : Char) : Bool :=
  c == '\t' || (0x20 ≤ c.toNat && c.toNat ≤ 0x26) || (0x28 ≤ c.toNat && c.toNat ≤ 0x7E) || 0x80 ≤ c.toNat

/-- A character before the text and rest that `r` gives. -/
def consText (c : Char) (r : Option (List Char × List Char)) : Option (List Char × List Char) :=
  r.map fun p => (c :: p.1, p.2)

/-- basic-string after its opening quotation mark: its text, with its escapes ([escaped]), and the rest after its
closing quotation mark. -/
def basicString? : List Char → Option (List Char × List Char)
  | '"' :: r => some ([], r)
  | '\\' :: 'x' :: a :: b :: r =>
    match codePoint? [a, b] with
    | some c => consText c (basicString? r)
    | none => none
  | '\\' :: 'u' :: a :: b :: c :: d :: r =>
    match codePoint? [a, b, c, d] with
    | some x => consText x (basicString? r)
    | none => none
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r =>
    match codePoint? [a, b, c, d, e, f, g, h] with
    | some x => consText x (basicString? r)
    | none => none
  | '\\' :: e :: r =>
    match escape? e with
    | some c => consText c (basicString? r)
    | none => none
  | c :: r => if basicUnescaped c then consText c (basicString? r) else none
  | [] => none

/-- literal-string after its opening apostrophe: its text and the rest after its closing apostrophe. -/
def literalString? : List Char → Option (List Char × List Char)
  | '\'' :: r => some ([], r)
  | c :: r => if literalChar c then consText c (literalString? r) else none
  | [] => none

/-- The input after the white space and newlines that start it. -/
def wsNewlines : List Char → List Char
  | ' ' :: r => wsNewlines r
  | '\t' :: r => wsNewlines r
  | '\n' :: r => wsNewlines r
  | '\r' :: '\n' :: r => wsNewlines r
  | s => s

theorem wsNewlines_length (s : List Char) : (wsNewlines s).length ≤ s.length := by
  induction s using wsNewlines.induct <;> simp_all [wsNewlines] <;> omega

theorem ws_length (s : List Char) : (ws s).length ≤ s.length := (List.dropWhile_suffix (l := s) wschar).length_le

/-- ml-basic-body and the delimiter that closes it (ml-basic-string-delim): its text, with its escapes, each newline
in it a line feed, and a backslash that ends a line (mlb-escaped-nl) nothing, with the white space and newlines after
it; and the rest. A run of three to five quotation marks closes it, all but three of them in the text. -/
def mlBasicBody? (s : List Char) : Option (List Char × List Char) :=
  match s with
  | '"' :: '"' :: '"' :: '"' :: '"' :: r => some (['"', '"'], r)
  | '"' :: '"' :: '"' :: '"' :: r => some (['"'], r)
  | '"' :: '"' :: '"' :: r => some ([], r)
  | '\\' :: 'x' :: a :: b :: r =>
    match codePoint? [a, b] with
    | some c => consText c (mlBasicBody? r)
    | none => none
  | '\\' :: 'u' :: a :: b :: c :: d :: r =>
    match codePoint? [a, b, c, d] with
    | some x => consText x (mlBasicBody? r)
    | none => none
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r =>
    match codePoint? [a, b, c, d, e, f, g, h] with
    | some x => consText x (mlBasicBody? r)
    | none => none
  | '\\' :: e :: r =>
    match escape? e with
    | some c => consText c (mlBasicBody? r)
    | none =>
      match _h : newline? (ws (e :: r)) with
      | some t => mlBasicBody? (wsNewlines t)
      | none => none
  | '\n' :: r => consText '\n' (mlBasicBody? r)
  | '\r' :: '\n' :: r => consText '\n' (mlBasicBody? r)
  | c :: r => if c == '"' || basicUnescaped c then consText c (mlBasicBody? r) else none
  | [] => none
termination_by s.length
decreasing_by
  all_goals try (simp only [List.length_cons]; omega)
  have := newline?_length _h
  have := ws_length (e :: r)
  have := wsNewlines_length t
  simp only [List.length_cons] at *
  omega

/-- ml-literal-body and the delimiter that closes it (ml-literal-string-delim): its text, each newline in it a line
feed, and the rest. A run of three to five apostrophes closes it, all but three of them in the text. -/
def mlLiteralBody? : List Char → Option (List Char × List Char)
  | '\'' :: '\'' :: '\'' :: '\'' :: '\'' :: r => some (['\'', '\''], r)
  | '\'' :: '\'' :: '\'' :: '\'' :: r => some (['\''], r)
  | '\'' :: '\'' :: '\'' :: r => some ([], r)
  | '\n' :: r => consText '\n' (mlLiteralBody? r)
  | '\r' :: '\n' :: r => consText '\n' (mlLiteralBody? r)
  | c :: r => if c == '\'' || literalChar c then consText c (mlLiteralBody? r) else none
  | [] => none

/-- string at the head of `s` ([string]): its text and the rest. A newline right after the delimiter that opens a
multi-line string is not in its text. -/
def string? : List Char → Option (List Char × List Char)
  | '"' :: '"' :: '"' :: r => mlBasicBody? ((newline? r).getD r)
  | '"' :: r => basicString? r
  | '\'' :: '\'' :: '\'' :: r => mlLiteralBody? ((newline? r).getD r)
  | '\'' :: r => literalString? r
  | _ => none

/-! ### Keys -/

/-- A character of unquoted-key: an ASCII letter or digit, `-` or `_`. -/
def unquotedKeyChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_'

/-- simple-key at the head of `s`: a basic or literal string on one line (quoted-key), or an unquoted key; its name
and the rest. -/
def simpleKey? (s : List Char) : Option (String × List Char) :=
  match s with
  | '"' :: r => (basicString? r).map fun p => (String.ofList p.1, p.2)
  | '\'' :: r => (literalString? r).map fun p => (String.ofList p.1, p.2)
  | _ =>
    if (s.takeWhile unquotedKeyChar).isEmpty then none
    else some (String.ofList (s.takeWhile unquotedKeyChar), s.dropWhile unquotedKeyChar)

/-- key at the head of `s`: simple keys, with dot-sep between them (dotted-key); their names and the rest after the
last. -/
inductive Key : List Char → List String → List Char → Prop
  | simple {s r : List Char} {k : String} : simpleKey? s = some (k, r) → (ws r).head? ≠ some '.' → Key s [k] r
  | dotted {s r t u : List Char} {k : String} {ks : List String} :
      simpleKey? s = some (k, r) → ws r = '.' :: t → Key (ws t) ks u → Key s (k :: ks) u

/-! ### Integers and floats -/

/-- `*( ok / "_" ok )` after a digit, at the head of `s`: the digits, without the underscores, and the rest. -/
def moreDigits (ok : Char → Bool) (s : List Char) : List Char × List Char :=
  match s with
  | '_' :: c :: r => if ok c then (c :: (moreDigits ok r).1, (moreDigits ok r).2) else ([], s)
  | c :: r => if ok c then (c :: (moreDigits ok r).1, (moreDigits ok r).2) else ([], s)
  | [] => ([], [])

/-- `ok *( ok / "_" ok )` at the head of `s`: the digits, at least one, without the underscores, and the rest. -/
def digits? (ok : Char → Bool) : List Char → Option (List Char × List Char)
  | c :: r => if ok c then some (c :: (moreDigits ok r).1, (moreDigits ok r).2) else none
  | [] => none

/-- The value of digits in base 2, 8 or 16. -/
def baseValue (base : Nat) (ds : List Char) : Nat :=
  ds.foldl (fun n c => n * base + (Rfc8259.hexValue? c).getD 0) 0

/-- hex-int, oct-int or bin-int at the head of `s`: its value and the rest. -/
def prefixed? : List Char → Option (Value × List Char)
  | '0' :: 'x' :: r => (digits? (fun c => (Rfc8259.hexValue? c).isSome) r).map fun p => (.integer (baseValue 16 p.1), p.2)
  | '0' :: 'o' :: r => (digits? (fun c => '0' ≤ c && c ≤ '7') r).map fun p => (.integer (baseValue 8 p.1), p.2)
  | '0' :: 'b' :: r => (digits? (fun c => c == '0' || c == '1') r).map fun p => (.integer (baseValue 2 p.1), p.2)
  | _ => none

/-- `[ minus / plus ]`: whether a minus sign starts `s`, and the rest after the sign. -/
def sign : List Char → Bool × List Char
  | '-' :: r => (true, r)
  | '+' :: r => (false, r)
  | r => (false, r)

/-- unsigned-dec-int at the head of `s`: `0`, or a digit from 1 to 9 and more digits; the digits and the rest. -/
def unsignedDec? : List Char → Option (List Char × List Char)
  | '0' :: r => some (['0'], r)
  | c :: r =>
    if '1' ≤ c && c ≤ '9' then some (c :: (moreDigits Char.isDigit r).1, (moreDigits Char.isDigit r).2) else none
  | [] => none

/-- dec-int, then frac and exp, each optional ([float]), at the head of `s`: the value that `Rfc8259.numberOf` gives
it, an integer when it has neither, and the rest. -/
def decimal? (s : List Char) : Option (Value × List Char) := do
  let (whole, r) ← unsignedDec? (sign s).2
  let (fraction, r) ← match r with
    | '.' :: t => (digits? Char.isDigit t).map fun p => (some p.1, p.2)
    | _ => some (none, r)
  let (exponent, r) ← match r with
    | e :: t =>
      if e == 'e' || e == 'E' then
        (digits? Char.isDigit (sign t).2).map fun p =>
          (some (if (sign t).1 then -(Rfc8259.digitsValue p.1 : Int) else Rfc8259.digitsValue p.1), p.2)
      else some (none, r)
    | [] => some (none, [])
  return (Rfc8259.numberOf (sign s).1 whole fraction exponent, r)

/-! ### Dates and times -/

/-- The value of the decimal digits `ds`; none when one is not a digit. -/
def decimalDigits? (ds : List Char) : Option Nat :=
  if ds.all Char.isDigit then some (Rfc8259.digitsValue ds) else none

/-- full-date at the head of `s`, a valid date: the date and the rest. -/
def fullDate? : List Char → Option (LocalDate × List Char)
  | y₁ :: y₂ :: y₃ :: y₄ :: '-' :: m₁ :: m₂ :: '-' :: d₁ :: d₂ :: r =>
    match decimalDigits? [y₁, y₂, y₃, y₄], decimalDigits? [m₁, m₂], decimalDigits? [d₁, d₂] with
    | some year, some month, some day =>
      if v : LocalDate.Valid year month day then some (⟨year, month, day, v⟩, r) else none
    | _, _, _ => none
  | _ => none

/-- The nanoseconds of the digits of a fraction of a second (time-secfrac): its first nine digits. -/
def nanoseconds (ds : List Char) : Nat := Rfc8259.digitsValue ((ds ++ List.replicate 9 '0').take 9)

/-- `":" time-second [ time-secfrac ]` at the head of `s`, when it is there: the seconds, the nanoseconds and the
rest; else 0, 0 and `s`. -/
def seconds (s : List Char) : Nat × Nat × List Char :=
  match s with
  | ':' :: a :: b :: r =>
    match decimalDigits? [a, b], r with
    | some second, '.' :: c :: t =>
      if c.isDigit then (second, nanoseconds (c :: t.takeWhile Char.isDigit), t.dropWhile Char.isDigit)
      else (second, 0, r)
    | some second, _ => (second, 0, r)
    | none, _ => (0, 0, s)
  | _ => (0, 0, s)

/-- partial-time at the head of `s`, a valid time: the time, its seconds 0 when they are left out, and the rest. -/
def partialTime? : List Char → Option (LocalTime × List Char)
  | h₁ :: h₂ :: ':' :: m₁ :: m₂ :: r =>
    match decimalDigits? [h₁, h₂], decimalDigits? [m₁, m₂] with
    | some hour, some minute =>
      if v : LocalTime.Valid hour minute (seconds r).1 (seconds r).2.1 then
        some (⟨hour, minute, (seconds r).1, (seconds r).2.1, v⟩, (seconds r).2.2)
      else none
    | _, _ => none
  | _ => none

/-- time-offset at the head of `s`: `Z` or `z`, or a sign, hours and minutes (time-numoffset); the offset in minutes,
and the rest. -/
def timeOffset? : List Char → Option (Int × List Char)
  | 'Z' :: r => some (0, r)
  | 'z' :: r => some (0, r)
  | c :: h₁ :: h₂ :: ':' :: m₁ :: m₂ :: r =>
    if c == '+' || c == '-' then
      match decimalDigits? [h₁, h₂], decimalDigits? [m₁, m₂] with
      | some hours, some minutes =>
        if hours ≤ 23 ∧ minutes ≤ 59 then
          some ((if c == '-' then -1 else 1) * ((hours * 60 + minutes : Nat) : Int), r)
        else none
      | _, _ => none
    else none
  | _ => none

/-- date-time at the head of `s`: a full date, then `T`, `t` or a space and a partial time, then a time offset, the
last two each optional (offset-date-time, local-date-time, local-date); or a partial time (local-time). The
date-time and the rest. -/
def dateTime? (s : List Char) : Option (DateTime × List Char) :=
  match fullDate? s with
  | some (d, c :: r) =>
    match (if c == 'T' || c == 't' || c == ' ' then partialTime? r else none) with
    | some (t, u) =>
      match timeOffset? u with
      | some (o, w) => if h : o.natAbs < 24 * 60 then some (.offsetDateTime ⟨d, t, o, h⟩, w) else none
      | none => some (.localDateTime ⟨d, t⟩, u)
    | none => some (.localDate d, c :: r)
  | some (d, []) => some (.localDate d, [])
  | none => (partialTime? s).map fun p => (.localTime p.1, p.2)

/-! ### Scalars -/

/-- A string, boolean, date-time, float or integer at the head of `s` ([val] but for arrays and inline tables): its
value and the rest; a date-time is the string that `DateTime.text` writes for it. None for `inf` and `nan`, which no
value holds. -/
def scalar? (s : List Char) : Option (Value × List Char) :=
  match string? s, s with
  | some (t, r), _ => some (.string (String.ofList t), r)
  | none, 't' :: 'r' :: 'u' :: 'e' :: r => some (.boolean true, r)
  | none, 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.boolean false, r)
  | none, _ =>
    match dateTime? s with
    | some (d, r) => some (.string d.text, r)
    | none => (prefixed? s).or (decimal? s)

/-! ### Tables -/

/-- How a table that the expressions build came to be. -/
inductive Kind where
  /-- Made by a header for a table under it, as `[x.y]` makes `x`; a header may define it later. -/
  | implicit
  /-- Defined by a header, or an element of an array of tables. -/
  | header
  /-- Made by the dotted keys of the key/value pairs of the `n`th section: those under the `n`th header, or before
  every header when `n` is 0, or those of an inline table. -/
  | dotted (n : Nat)
  deriving DecidableEq

/-- A table or an array of tables as the expressions build it, or a value, which no expression extends. -/
inductive Node where
  | value (v : Value)
  | table (kind : Kind) (members : List (String × Node))
  /-- An array of tables, the members of its elements newest first. -/
  | tables (elements : List (List (String × Node)))

mutual

/-- The value of a node, the elements of an array of tables oldest first. -/
def Node.toValue : Node → Value
  | .value v => v
  | .table _ ms => .table (Node.membersValue ms).toArray
  | .tables es => .array (Node.elementsValue es).reverse.toArray

/-- The values of the members of a table. -/
def Node.membersValue : List (String × Node) → List (String × Value)
  | [] => []
  | (k, n) :: rest => (k, n.toValue) :: Node.membersValue rest

/-- The values of the elements of an array of tables. -/
def Node.elementsValue : List (List (String × Node)) → List Value
  | [] => []
  | ms :: rest => .table (Node.membersValue ms).toArray :: Node.elementsValue rest

end

/-- The members `ms` with the member at key `k` replaced by `n`. -/
def replace (ms : List (String × Node)) (k : String) (n : Node) : List (String × Node) :=
  ms.map fun p => if p.1 = k then (k, n) else p

/-- The members of a table with the key/value pair `ks = v` of the `n`th section put in them: each key but the last
names a table that dotted keys of that section made, which it makes when absent, and the last key is absent. None
when the pair would define a key twice, or extend what it does not define: a table that a header defined or made for
a table under it, a table that dotted keys of another section made, an array of tables, an inline table or an
array. -/
def put (n : Nat) (ms : List (String × Node)) : List String → Value → Option (List (String × Node))
  | [], _ => none
  | [k], v => if (ms.lookup k).isSome then none else some (ms ++ [(k, .value v)])
  | k :: ks, v =>
    match ms.lookup k with
    | none => (put n [] ks v).map fun inner => ms ++ [(k, .table (.dotted n) inner)]
    | some (.table (.dotted m) inner) =>
      if m = n then (put n inner ks v).map fun inner => replace ms k (.table (.dotted n) inner) else none
    | some _ => none

/-- The table that the key/value pairs of an inline table define ([inline-table]): tables that its dotted keys make,
which only its pairs extend, and values. -/
def inlineTable (kvs : List (List String × Value)) : Option Value :=
  (kvs.foldlM (fun ms kv => put 0 ms kv.1 kv.2) []).map fun ms => (Node.table .header ms).toValue

/-- The members `ms` with `f` applied, for a header's key, to the members of the table that holds the table it names
and to its last name: each name before the last names a table, which is made implicit when absent, or an array of
tables, whose newest element it then names. -/
def underHeader (f : String → List (String × Node) → Option (List (String × Node))) :
    List String → List (String × Node) → Option (List (String × Node))
  | [], _ => none
  | [k], ms => f k ms
  | k :: ks, ms =>
    match ms.lookup k with
    | none => (underHeader f ks []).map fun inner => ms ++ [(k, .table .implicit inner)]
    | some (.table kind inner) => (underHeader f ks inner).map fun inner => replace ms k (.table kind inner)
    | some (.tables (newest :: older)) =>
      (underHeader f ks newest).map fun newest => replace ms k (.tables (newest :: older))
    | some _ => none

/-- The table of a header ([std-table]) at key `k` of members `ms`, defined: made when absent, or an implicit one
defined. -/
def defineTable (k : String) (ms : List (String × Node)) : Option (List (String × Node)) :=
  match ms.lookup k with
  | none => some (ms ++ [(k, .table .header [])])
  | some (.table .implicit inner) => some (replace ms k (.table .header inner))
  | some _ => none

/-- An element appended for a header of an array of tables ([array-table]) at key `k` of members `ms`: to its array
of tables, made when absent. -/
def appendTable (k : String) (ms : List (String × Node)) : Option (List (String × Node)) :=
  match ms.lookup k with
  | none => some (ms ++ [(k, .tables [[]])])
  | some (.tables es) => some (replace ms k (.tables ([] :: es)))
  | some _ => none

/-- The members `ms` with `f` applied to the members of the table that the names name, through tables and the newest
elements of arrays of tables. -/
def within (f : List (String × Node) → Option (List (String × Node))) :
    List String → List (String × Node) → Option (List (String × Node))
  | [], ms => f ms
  | k :: ks, ms =>
    match ms.lookup k with
    | some (.table kind inner) => (within f ks inner).map fun inner => replace ms k (.table kind inner)
    | some (.tables (newest :: older)) =>
      (within f ks newest).map fun newest => replace ms k (.tables (newest :: older))
    | _ => none

/-! ### Values, key/value pairs and expressions -/

mutual

/-- val at the head of `s`: a scalar, an array ([array]) or an inline table ([inline-table]); its value and the
rest. -/
inductive Val : List Char → Value → List Char → Prop
  | scalar {s r : List Char} {v : Value} : scalar? s = some (v, r) → Val s v r
  | array {s r : List Char} {xs : List Value} : Values (wscn s) xs r → Val ('[' :: s) (.array xs.toArray) r
  | inlineTable {s r : List Char} {kvs : List (List String × Value)} {v : Value} :
      KeyVals (wscn s) kvs r → inlineTable kvs = some v → Val ('{' :: s) v r

/-- The values of an array after `[` and ws-comment-newline ([array-values]), and the `]` after them: each followed
by ws-comment-newline, and by a comma and ws-comment-newline but the last, whose comma is optional; the values and
the rest. -/
inductive Values : List Char → List Value → List Char → Prop
  | nil {r : List Char} : Values (']' :: r) [] r
  | last {s t r : List Char} {x : Value} : Val s x t → wscn t = ']' :: r → Values s [x] r
  | cons {s t u r : List Char} {x : Value} {xs : List Value} :
      Val s x t → wscn t = ',' :: u → Values (wscn u) xs r → Values s (x :: xs) r

/-- The key/value pairs of an inline table after `{` and ws-comment-newline ([inline-table-keyvals]), and the `}`
after them: each followed by ws-comment-newline, and by a comma and ws-comment-newline but the last, whose comma is
optional; the pairs and the rest. -/
inductive KeyVals : List Char → List (List String × Value) → List Char → Prop
  | nil {r : List Char} : KeyVals ('}' :: r) [] r
  | last {s t r : List Char} {kv : List String × Value} : KeyVal s kv t → wscn t = '}' :: r → KeyVals s [kv] r
  | cons {s t u r : List Char} {kv : List String × Value} {kvs : List (List String × Value)} :
      KeyVal s kv t → wscn t = ',' :: u → KeyVals (wscn u) kvs r → KeyVals s (kv :: kvs) r

/-- keyval at the head of `s`: a key, `=` with white space around it (keyval-sep), and a value; the key's names and
the value, and the rest. -/
inductive KeyVal : List Char → List String × Value → List Char → Prop
  | mk {s t u r : List Char} {k : List String} {v : Value} :
      Key s k t → ws t = '=' :: u → Val (ws u) v r → KeyVal s (k, v) r

end

/-- An expression ([expression]) but a blank or comment one: a key/value pair, or the header of a table
([std-table]) or of an array of tables ([array-table]), which names it by a key. -/
inductive Expression where
  | keyval (key : List String) (v : Value)
  | table (key : List String)
  | arrayTable (key : List String)

/-- The expressions of a TOML text ([toml]) from the start of a line: each after white space, and the end of its line
after it ([expression]), and the blank and comment lines between them. -/
inductive Expressions : List Char → List Expression → Prop
  | nil : Expressions [] []
  | blank {s r : List Char} {es : List Expression} :
      s ≠ [] → endOfLine? s = some r → Expressions r es → Expressions s es
  | keyval {s t r : List Char} {k : List String} {v : Value} {es : List Expression} :
      KeyVal (ws s) (k, v) t → endOfLine? t = some r → Expressions r es → Expressions s (.keyval k v :: es)
  | table {s t u w r : List Char} {k : List String} {es : List Expression} :
      ws s = '[' :: t → Key (ws t) k u → ws u = ']' :: w → endOfLine? w = some r → Expressions r es →
      Expressions s (.table k :: es)
  | arrayTable {s t u w r : List Char} {k : List String} {es : List Expression} :
      ws s = '[' :: '[' :: t → Key (ws t) k u → ws u = ']' :: ']' :: w → endOfLine? w = some r →
      Expressions r es → Expressions s (.arrayTable k :: es)

/-- The table that expressions build as they are read: the root table's members, the names of the current table,
which the last header names (the root's before every header), and the number of headers so far. -/
structure State where
  root : List (String × Node)
  current : List String
  headers : Nat

/-- The state after an expression: a key/value pair put in the current table, as one of the current section; a
header's table defined, or its array's new element appended, which becomes the current table of a new section. -/
def State.step (st : State) : Expression → Option State
  | .keyval k v => (within (fun ms => put st.headers ms k v) st.current st.root).map fun root => { st with root }
  | .table k => (underHeader defineTable k st.root).map fun root => ⟨root, k, st.headers + 1⟩
  | .arrayTable k => (underHeader appendTable k st.root).map fun root => ⟨root, k, st.headers + 1⟩

/-- The table that the expressions build, its members, and those of the tables in it, sorted by key. -/
def build (es : List Expression) : Option Value :=
  (es.foldlM State.step ⟨[], [], 0⟩).map fun st => (Node.table .header st.root).toValue.sorted

/-! ### Texts -/

/-- A TOML text that holds `v`: its expressions, which build the table `v`. -/
def Text (cs : List Char) (v : Value) : Prop := ∃ es, Expressions cs es ∧ build es = some v

/-- The bytes are UTF-8, and their text holds `v` as TOML. -/
def Holds (b : ByteArray) (v : Value) : Prop := ∃ s, String.fromUTF8? b = some s ∧ Text s.toList v

/-! ### The values that TOML texts hold -/

mutual

/-- Whether no null is in the value, as TOML has none. -/
def noNull : Value → Bool
  | .null => false
  | .array ⟨items⟩ => itemsNoNull items
  | .table ⟨members⟩ => membersNoNull members
  | _ => true

/-- Whether no null is in the items. -/
def itemsNoNull : List Value → Bool
  | [] => true
  | v :: rest => noNull v && itemsNoNull rest

/-- Whether no null is in the members' values. -/
def membersNoNull : List (String × Value) → Bool
  | [] => true
  | (_, v) :: rest => noNull v && membersNoNull rest

end

end ExactJSON.TOML

end
