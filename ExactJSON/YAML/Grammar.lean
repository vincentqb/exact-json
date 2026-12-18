module

public import ExactJSON.Rfc8259

@[expose] public section

namespace ExactJSON.YAML

def printable (c : Char) : Bool :=
  let n := c.toNat
  n == 0x09 || n == 0x0A || n == 0x0D || (0x20 ≤ n && n ≤ 0x7E) || n == 0x85 || (0xA0 ≤ n && n ≤ 0xD7FF) ||
    (0xE000 ≤ n && n ≤ 0xFFFD) || 0x10000 ≤ n

def jsonChar (c : Char) : Bool := c == '\t' || 0x20 ≤ c.toNat

def indicator (c : Char) : Bool :=
  ['-', '?', ':', ',', '[', ']', '{', '}', '#', '&', '*', '!', '|', '>', '\'', '"', '%', '@', '`'].contains c

def flowIndicator (c : Char) : Bool := [',', '[', ']', '{', '}'].contains c

def breakChar (c : Char) : Bool := c == '\n' || c == '\r'

def nbChar (c : Char) : Bool := printable c && !breakChar c && c != '\uFEFF'

def white (c : Char) : Bool := c == ' ' || c == '\t'

def nsChar (c : Char) : Bool := nbChar c && !white c

def lineBreak? : List Char → Option (List Char)
  | '\r' :: '\n' :: r => some r
  | '\r' :: r => some r
  | '\n' :: r => some r
  | _ => none

def lineEnd? : List Char → Option (List Char)
  | [] => some []
  | s => lineBreak? s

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

def commentLines (s : List Char) : List Char :=
  match s with
  | [] => []
  | c :: t =>
    match _h : restOfLine? true (c :: t) with
    | some r => commentLines r
    | none => c :: t
termination_by s.length
decreasing_by exact restOfLine?_length _h (List.cons_ne_nil c t)

def indentOf (s : List Char) : Nat := (s.takeWhile (· == ' ')).length

def linePrefix? (n : Int) (s : List Char) : Option (List Char) :=
  if n ≤ indentOf s then some (s.dropWhile white) else none

def separate? (n : Int) (s : List Char) : Option (List Char) :=
  match restOfLine? false s with
  | some r => linePrefix? n (commentLines r)
  | none => if s.head?.any white then some (s.dropWhile white) else none

def sep (n : Int) (s : List Char) : List Char := (separate? n s).getD s

def plainSafe (inFlow : Bool) (c : Char) : Bool := nsChar c && !(inFlow && flowIndicator c)

def plainFirst (inFlow : Bool) : List Char → Bool
  | c :: r => (nsChar c && !indicator c) || ((c == '?' || c == ':' || c == '-') && r.head?.any (plainSafe inFlow))
  | [] => false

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

def plain? (inFlow : Bool) : List Char → Option (List Char × List Char)
  | c :: s => if plainFirst inFlow (c :: s) then some (c :: (plainRest inFlow s).1, (plainRest inFlow s).2) else none
  | [] => none

def singleQuoted? : List Char → Option (List Char × List Char)
  | '\'' :: '\'' :: r => (singleQuoted? r).map fun p => ('\'' :: p.1, p.2)
  | '\'' :: r => some ([], r)
  | c :: r => if jsonChar c then (singleQuoted? r).map fun p => (c :: p.1, p.2) else none
  | [] => none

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

def consText (c : Char) (r : Option (List Char × List Char)) : Option (List Char × List Char) :=
  r.map fun p => (c :: p.1, p.2)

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

def quoted? : List Char → Option (List Char × List Char)
  | '\'' :: s => singleQuoted? s
  | '"' :: s => doubleQuoted? s
  | _ => none

def sign : List Char → Bool × List Char
  | '-' :: r => (true, r)
  | '+' :: r => (false, r)
  | r => (false, r)

def exponent? : List Char → Option (Option Int)
  | [] => some none
  | e :: r =>
    if (e == 'e' || e == 'E') && !(sign r).2.isEmpty && (sign r).2.all Char.isDigit then
      some (some (if (sign r).1 then -(Rfc8259.digitsValue (sign r).2 : Int) else Rfc8259.digitsValue (sign r).2))
    else none

def decimal? (t : List Char) : Option Value :=
  let whole := (sign t).2.takeWhile Char.isDigit
  match (sign t).2.drop whole.length with
  | '.' :: r =>
    let fraction := r.takeWhile Char.isDigit
    if whole.isEmpty && fraction.isEmpty then none
    else (exponent? (r.drop fraction.length)).map (Rfc8259.numberOf (sign t).1 whole (some fraction))
  | r => if whole.isEmpty then none else (exponent? r).map (Rfc8259.numberOf (sign t).1 whole none)

def digitsIn (base : Nat) (ds : List Char) : Option Nat :=
  ds.foldlM (fun n c => (Rfc8259.hexValue? c).bind fun d => if d < base then some (n * base + d) else none) 0

def based? : List Char → Option Value
  | '0' :: 'o' :: d :: ds => (digitsIn 8 (d :: ds)).map fun n => .integer n
  | '0' :: 'x' :: d :: ds => (digitsIn 16 (d :: ds)).map fun n => .integer n
  | _ => none

def special (t : List Char) : Bool :=
  [['.', 'i', 'n', 'f'], ['.', 'I', 'n', 'f'], ['.', 'I', 'N', 'F']].contains (sign t).2 ||
    [['.', 'n', 'a', 'n'], ['.', 'N', 'a', 'N'], ['.', 'N', 'A', 'N']].contains t

def resolve (t : List Char) : Option Value :=
  if [['~'], ['n', 'u', 'l', 'l'], ['N', 'u', 'l', 'l'], ['N', 'U', 'L', 'L']].contains t then some .null
  else if [['t', 'r', 'u', 'e'], ['T', 'r', 'u', 'e'], ['T', 'R', 'U', 'E']].contains t then some (.boolean true)
  else if [['f', 'a', 'l', 's', 'e'], ['F', 'a', 'l', 's', 'e'], ['F', 'A', 'L', 'S', 'E']].contains t then
    some (.boolean false)
  else if special t then none
  else some (((based? t).or (decimal? t)).getD (.string (String.ofList t)))

inductive Chomping where
  | strip
  | clip
  | keep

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

def chomp (c : Chomping) (kept : List Char) (text : Bool) : List Char :=
  match c with
  | .strip => (kept.reverse.dropWhile (· == '\n')).reverse
  | .clip => (kept.reverse.dropWhile (· == '\n')).reverse ++ (if text then ['\n'] else [])
  | .keep => kept

def trail (ind : Nat) (s : List Char) : List Char :=
  if indentOf s < ind ∧ (s.drop (indentOf s)).head? = some '#' then
    match restOfLine? true s with
    | some r => commentLines r
    | none => s
  else s

def literal? (n : Int) (s : List Char) : Option (String × List Char) := do
  let u ← restOfLine? false (header s).2.2
  let ind ← match (header s).1 with
    | some m => if 0 ≤ n then some (n.toNat + m) else none
    | none => detect n u 0
  let lines ← literalLines ind u
  return (String.ofList (chomp (header s).2.1 lines.1 lines.2.1), trail ind lines.2.2)

def marker : List Char → Bool
  | a :: b :: c :: r =>
    ((a == '-' && b == '-' && c == '-') || (a == '.' && b == '.' && c == '.')) && r.head?.all fun c => white c || breakChar c
  | _ => false

def seqStart : List Char → Bool
  | '-' :: r => !r.head?.any nsChar
  | _ => false

def lineAt (k : Nat) (s : List Char) : Option (List Char) :=
  if indentOf s = k ∧ (s.drop k).head?.any nsChar then some (s.drop k) else none

def blockKey? (s : List Char) : Option (String × List Char) :=
  match quoted? s, plain? false s with
  | some (t, r), _ => some (String.ofList t, r)
  | none, some (t, r) =>
    match resolve t with
    | some (.string k) => some (k, r)
    | _ => none
  | none, none => none

mutual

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
      sep n s = '}' :: r → FlowNode n inFlow ('{' :: s) (.table .nil) r
  | mapping {n : Int} {inFlow : Bool} {s r : List Char} {ms : List (String × Value)} {t : Members none} :
      FlowPairs n (sep n s) ms r → t.toList.Perm ms → FlowNode n inFlow ('{' :: s) (.table t) r

inductive FlowEntries : Int → List Char → List Value → List Char → Prop
  | last {n : Int} {s t r : List Char} {x : Value} :
      FlowNode n true s x t → sep n t = ']' :: r → FlowEntries n s [x] r
  | trailing {n : Int} {s t u r : List Char} {x : Value} :
      FlowNode n true s x t → sep n t = ',' :: u → sep n u = ']' :: r → FlowEntries n s [x] r
  | cons {n : Int} {s t u r : List Char} {x : Value} {xs : List Value} :
      FlowNode n true s x t → sep n t = ',' :: u → FlowEntries n (sep n u) xs r → FlowEntries n s (x :: xs) r

inductive FlowPairs : Int → List Char → List (String × Value) → List Char → Prop
  | last {n : Int} {s t r : List Char} {m : String × Value} :
      FlowPair n s m t → sep n t = '}' :: r → FlowPairs n s [m] r
  | trailing {n : Int} {s t u r : List Char} {m : String × Value} :
      FlowPair n s m t → sep n t = ',' :: u → sep n u = '}' :: r → FlowPairs n s [m] r
  | cons {n : Int} {s t u r : List Char} {m : String × Value} {ms : List (String × Value)} :
      FlowPair n s m t → sep n t = ',' :: u → FlowPairs n (sep n u) ms r → FlowPairs n s (m :: ms) r

inductive FlowPair : Int → List Char → String × Value → List Char → Prop
  | plain {n : Int} {s t u w x r : List Char} {k : String} {v : Value} :
      plain? true s = some (t, u) → resolve t = some (.string k) → sep n u = ':' :: w →
      w.head?.any (plainSafe true) = false → separate? n w = some x → FlowNode n true x v r → FlowPair n s (k, v) r
  | quoted {n : Int} {s t u w r : List Char} {v : Value} :
      quoted? s = some (t, u) → sep n u = ':' :: w → FlowNode n true (sep n w) v r →
      FlowPair n s (String.ofList t, v) r

inductive BlockAfter : Int → Bool → List Char → Value → List Char → Prop
  | literal {n : Int} {out : Bool} {s t r : List Char} {text : String} :
      s.head?.any white = true → s.dropWhile white = '|' :: t → literal? n t = some (text, r) →
      BlockAfter n out s (.string text) r
  | flow {n : Int} {out : Bool} {s t u : List Char} {v : Value} :
      s.head?.any white = true → FlowNode (n + 1) false (s.dropWhile white) v t → restOfLine? false t = some u →
      BlockAfter n out s v (commentLines u)
  | lines {n : Int} {out : Bool} {s t r : List Char} {v : Value} :
      restOfLine? false s = some t → BlockLines n out (commentLines t) v r → BlockAfter n out s v r

inductive BlockLines : Int → Bool → List Char → Value → List Char → Prop
  | literal {n : Int} {out : Bool} {s t r : List Char} {text : String} :
      linePrefix? (n + 1) s = some ('|' :: t) → literal? n t = some (text, r) → BlockLines n out s (.string text) r
  | sequence {n : Int} {out : Bool} {s r : List Char} {xs : List Value} :
      seqStart (s.drop (indentOf s)) = true → n + (if out then 0 else 1) ≤ indentOf s →
      SeqFrom (indentOf s) (s.drop (indentOf s)) xs r → BlockLines n out s (.array xs.toArray) r
  | mapping {n : Int} {out : Bool} {s r : List Char} {ms : List (String × Value)} {t : Members none} :
      n + 1 ≤ indentOf s → MapFrom (indentOf s) (s.drop (indentOf s)) ms r → t.toList.Perm ms →
      BlockLines n out s (.table t) r
  | flow {n : Int} {out : Bool} {s t u w : List Char} {v : Value} :
      linePrefix? (n + 1) s = some t → FlowNode (n + 1) false t v u → restOfLine? false u = some w →
      BlockLines n out s v (commentLines w)
  | empty {n : Int} {out : Bool} {s : List Char} :
      (s = [] ∨ (indentOf s : Int) ≤ n ∧ ¬(out = true ∧ (indentOf s : Int) = n ∧ seqStart (s.drop (indentOf s)) = true)) →
      BlockLines n out s .null s

inductive SeqFrom : Nat → List Char → List Value → List Char → Prop
  | last {k : Nat} {s r : List Char} {x : Value} :
      SeqEntry k s x r → ¬(indentOf r = k ∧ seqStart (r.drop k) = true) → SeqFrom k ('-' :: s) [x] r
  | cons {k : Nat} {s r r' : List Char} {x : Value} {xs : List Value} :
      SeqEntry k s x r → indentOf r = k → seqStart (r.drop k) = true → SeqFrom k (r.drop k) xs r' →
      SeqFrom k ('-' :: s) (x :: xs) r'

inductive SeqEntry : Nat → List Char → Value → List Char → Prop
  | sequence {k : Nat} {s r : List Char} {xs : List Value} :
      1 ≤ indentOf s → seqStart (s.drop (indentOf s)) = true → SeqFrom (k + 1 + indentOf s) (s.drop (indentOf s)) xs r →
      SeqEntry k s (.array xs.toArray) r
  | mapping {k : Nat} {s r : List Char} {ms : List (String × Value)} {t : Members none} :
      1 ≤ indentOf s → MapFrom (k + 1 + indentOf s) (s.drop (indentOf s)) ms r → t.toList.Perm ms →
      SeqEntry k s (.table t) r
  | node {k : Nat} {s r : List Char} {v : Value} : BlockAfter k false s v r → SeqEntry k s v r

inductive MapFrom : Nat → List Char → List (String × Value) → List Char → Prop
  | last {k : Nat} {s r : List Char} {m : String × Value} : MapEntry k s m r → lineAt k r = none → MapFrom k s [m] r
  | cons {k : Nat} {s r u r' : List Char} {m : String × Value} {ms : List (String × Value)} :
      MapEntry k s m r → lineAt k r = some u → MapFrom k u ms r' → MapFrom k s (m :: ms) r'

inductive MapEntry : Nat → List Char → String × Value → List Char → Prop
  | mk {k : Nat} {s t u r : List Char} {key : String} {v : Value} :
      blockKey? s = some (key, t) → t.dropWhile white = ':' :: u → s.length - (':' :: u).length ≤ 1024 →
      BlockAfter k true u v r → MapEntry k s (key, v) r

end

def splitDocument (s : List Char) : List Char × List Char :=
  match _h : line s with
  | (_, some r) =>
    if marker r then (s.take (s.length - r.length), r)
    else ((s.take (s.length - r.length)) ++ (splitDocument r).1, (splitDocument r).2)
  | (_, none) => (s, [])
termination_by s.length
decreasing_by all_goals exact line_length _h

inductive Document : List Char → Value → Prop
  | explicit {s r : List Char} {v : Value} :
      marker ('-' :: '-' :: '-' :: s) = true → BlockAfter (-1) false s v r → commentLines r = [] →
      Document ('-' :: '-' :: '-' :: s) v
  | bare {s r : List Char} {v : Value} :
      s ≠ [] → marker s = false → BlockLines (-1) false s v r → commentLines r = [] → Document s v

inductive Ends : List Char → Prop
  | done : Ends []
  | suffix {t r : List Char} : restOfLine? false t = some r → Ends (commentLines r) → Ends ('.' :: '.' :: '.' :: t)

def Text (cs : List Char) (v : Value) : Prop :=
  Document (splitDocument (commentLines (match cs with | '\uFEFF' :: t => t | t => t))).1 v ∧
    Ends (splitDocument (commentLines (match cs with | '\uFEFF' :: t => t | t => t))).2

def Holds (b : ByteArray) (v : Value) : Prop := ∃ s, String.fromUTF8? b = some s ∧ Text s.toList v

end ExactJSON.YAML

end
