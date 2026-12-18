module

public import ExactJSON.Rfc8259
public import ExactJSON.Calendar

@[expose] public section

namespace ExactJSON.TOML

def wschar (c : Char) : Bool := c == ' ' || c == '\t'

def ws (s : List Char) : List Char := s.dropWhile wschar

def newline? : List Char → Option (List Char)
  | '\n' :: r => some r
  | '\r' :: '\n' :: r => some r
  | _ => none

def nonEol (c : Char) : Bool := c == '\t' || (0x20 ≤ c.toNat && c.toNat ≤ 0x7E) || 0x80 ≤ c.toNat

def comment? : List Char → Option (List Char)
  | '#' :: r => some (r.dropWhile nonEol)
  | _ => none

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

def codePoint? (ds : List Char) : Option Char := do
  let n ← ds.foldlM (fun n c => (Rfc8259.hexValue? c).map (n * 16 + ·)) 0
  if n < 0xD800 ∨ (0xE000 ≤ n ∧ n ≤ 0x10FFFF) then some (Char.ofNat n) else none

def basicUnescaped (c : Char) : Bool :=
  wschar c || c.toNat == 0x21 || (0x23 ≤ c.toNat && c.toNat ≤ 0x5B) || (0x5D ≤ c.toNat && c.toNat ≤ 0x7E) ||
    0x80 ≤ c.toNat

def literalChar (c : Char) : Bool :=
  c == '\t' || (0x20 ≤ c.toNat && c.toNat ≤ 0x26) || (0x28 ≤ c.toNat && c.toNat ≤ 0x7E) || 0x80 ≤ c.toNat

def consText (c : Char) (r : Option (List Char × List Char)) : Option (List Char × List Char) :=
  r.map fun p => (c :: p.1, p.2)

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

def literalString? : List Char → Option (List Char × List Char)
  | '\'' :: r => some ([], r)
  | c :: r => if literalChar c then consText c (literalString? r) else none
  | [] => none

def wsNewlines : List Char → List Char
  | ' ' :: r => wsNewlines r
  | '\t' :: r => wsNewlines r
  | '\n' :: r => wsNewlines r
  | '\r' :: '\n' :: r => wsNewlines r
  | s => s

theorem wsNewlines_length (s : List Char) : (wsNewlines s).length ≤ s.length := by
  induction s using wsNewlines.induct <;> simp_all [wsNewlines] <;> omega

theorem ws_length (s : List Char) : (ws s).length ≤ s.length := (List.dropWhile_suffix (l := s) wschar).length_le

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

def mlLiteralBody? : List Char → Option (List Char × List Char)
  | '\'' :: '\'' :: '\'' :: '\'' :: '\'' :: r => some (['\'', '\''], r)
  | '\'' :: '\'' :: '\'' :: '\'' :: r => some (['\''], r)
  | '\'' :: '\'' :: '\'' :: r => some ([], r)
  | '\n' :: r => consText '\n' (mlLiteralBody? r)
  | '\r' :: '\n' :: r => consText '\n' (mlLiteralBody? r)
  | c :: r => if c == '\'' || literalChar c then consText c (mlLiteralBody? r) else none
  | [] => none

def string? : List Char → Option (List Char × List Char)
  | '"' :: '"' :: '"' :: r => mlBasicBody? ((newline? r).getD r)
  | '"' :: r => basicString? r
  | '\'' :: '\'' :: '\'' :: r => mlLiteralBody? ((newline? r).getD r)
  | '\'' :: r => literalString? r
  | _ => none

def unquotedKeyChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_'

def simpleKey? (s : List Char) : Option (String × List Char) :=
  match s with
  | '"' :: r => (basicString? r).map fun p => (String.ofList p.1, p.2)
  | '\'' :: r => (literalString? r).map fun p => (String.ofList p.1, p.2)
  | _ =>
    if (s.takeWhile unquotedKeyChar).isEmpty then none
    else some (String.ofList (s.takeWhile unquotedKeyChar), s.dropWhile unquotedKeyChar)

inductive Key : List Char → List String → List Char → Prop
  | simple {s r : List Char} {k : String} : simpleKey? s = some (k, r) → (ws r).head? ≠ some '.' → Key s [k] r
  | dotted {s r t u : List Char} {k : String} {ks : List String} :
      simpleKey? s = some (k, r) → ws r = '.' :: t → Key (ws t) ks u → Key s (k :: ks) u

def moreDigits (ok : Char → Bool) (s : List Char) : List Char × List Char :=
  match s with
  | '_' :: c :: r => if ok c then (c :: (moreDigits ok r).1, (moreDigits ok r).2) else ([], s)
  | c :: r => if ok c then (c :: (moreDigits ok r).1, (moreDigits ok r).2) else ([], s)
  | [] => ([], [])

def digits? (ok : Char → Bool) : List Char → Option (List Char × List Char)
  | c :: r => if ok c then some (c :: (moreDigits ok r).1, (moreDigits ok r).2) else none
  | [] => none

def baseValue (base : Nat) (ds : List Char) : Nat :=
  ds.foldl (fun n c => n * base + (Rfc8259.hexValue? c).getD 0) 0

def prefixed? : List Char → Option (Value × List Char)
  | '0' :: 'x' :: r => (digits? (fun c => (Rfc8259.hexValue? c).isSome) r).map fun p => (.integer (baseValue 16 p.1), p.2)
  | '0' :: 'o' :: r => (digits? (fun c => '0' ≤ c && c ≤ '7') r).map fun p => (.integer (baseValue 8 p.1), p.2)
  | '0' :: 'b' :: r => (digits? (fun c => c == '0' || c == '1') r).map fun p => (.integer (baseValue 2 p.1), p.2)
  | _ => none

def sign : List Char → Bool × List Char
  | '-' :: r => (true, r)
  | '+' :: r => (false, r)
  | r => (false, r)

def unsignedDec? : List Char → Option (List Char × List Char)
  | '0' :: r => some (['0'], r)
  | c :: r =>
    if '1' ≤ c && c ≤ '9' then some (c :: (moreDigits Char.isDigit r).1, (moreDigits Char.isDigit r).2) else none
  | [] => none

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

def scalar? (s : List Char) : Option (Value × List Char) :=
  match string? s, s with
  | some (t, r), _ => some (.string (String.ofList t), r)
  | none, 't' :: 'r' :: 'u' :: 'e' :: r => some (.boolean true, r)
  | none, 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.boolean false, r)
  | none, _ =>
    match DateTime.read? s with
    | some (d, r) => some (.string d.text, r)
    | none => (prefixed? s).or (decimal? s)

inductive Kind where
  | implicit
  | header
  | dotted (n : Nat)
  deriving DecidableEq

inductive Node where
  | value (v : Value)
  | table (kind : Kind) (members : List (String × Node))
  | tables (elements : List (List (String × Node)))

mutual

def Node.toValue : Node → Value
  | .value v => v
  | .table _ ms => .tableOf (Node.membersValue ms)
  | .tables es => .array (Node.elementsValue es).reverse.toArray

def Node.membersValue : List (String × Node) → List (String × Value)
  | [] => []
  | (k, n) :: rest => (k, n.toValue) :: Node.membersValue rest

def Node.elementsValue : List (List (String × Node)) → List Value
  | [] => []
  | ms :: rest => .tableOf (Node.membersValue ms) :: Node.elementsValue rest

end

def replace (ms : List (String × Node)) (k : String) (n : Node) : List (String × Node) :=
  ms.map fun p => if p.1 = k then (k, n) else p

def put (n : Nat) (ms : List (String × Node)) : List String → Value → Option (List (String × Node))
  | [], _ => none
  | [k], v => if (ms.lookup k).isSome then none else some (ms ++ [(k, .value v)])
  | k :: ks, v =>
    match ms.lookup k with
    | none => (put n [] ks v).map fun inner => ms ++ [(k, .table (.dotted n) inner)]
    | some (.table (.dotted m) inner) =>
      if m = n then (put n inner ks v).map fun inner => replace ms k (.table (.dotted n) inner) else none
    | some _ => none

def inlineTable (kvs : List (List String × Value)) : Option Value :=
  (kvs.foldlM (fun ms kv => put 0 ms kv.1 kv.2) []).map fun ms => (Node.table .header ms).toValue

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

def defineTable (k : String) (ms : List (String × Node)) : Option (List (String × Node)) :=
  match ms.lookup k with
  | none => some (ms ++ [(k, .table .header [])])
  | some (.table .implicit inner) => some (replace ms k (.table .header inner))
  | some _ => none

def appendTable (k : String) (ms : List (String × Node)) : Option (List (String × Node)) :=
  match ms.lookup k with
  | none => some (ms ++ [(k, .tables [[]])])
  | some (.tables es) => some (replace ms k (.tables ([] :: es)))
  | some _ => none

def within (f : List (String × Node) → Option (List (String × Node))) :
    List String → List (String × Node) → Option (List (String × Node))
  | [], ms => f ms
  | k :: ks, ms =>
    match ms.lookup k with
    | some (.table kind inner) => (within f ks inner).map fun inner => replace ms k (.table kind inner)
    | some (.tables (newest :: older)) =>
      (within f ks newest).map fun newest => replace ms k (.tables (newest :: older))
    | _ => none

mutual

inductive Val : List Char → Value → List Char → Prop
  | scalar {s r : List Char} {v : Value} : scalar? s = some (v, r) → Val s v r
  | array {s r : List Char} {xs : List Value} : Values (wscn s) xs r → Val ('[' :: s) (.array xs.toArray) r
  | inlineTable {s r : List Char} {kvs : List (List String × Value)} {v : Value} :
      KeyVals (wscn s) kvs r → inlineTable kvs = some v → Val ('{' :: s) v r

inductive Values : List Char → List Value → List Char → Prop
  | nil {r : List Char} : Values (']' :: r) [] r
  | last {s t r : List Char} {x : Value} : Val s x t → wscn t = ']' :: r → Values s [x] r
  | cons {s t u r : List Char} {x : Value} {xs : List Value} :
      Val s x t → wscn t = ',' :: u → Values (wscn u) xs r → Values s (x :: xs) r

inductive KeyVals : List Char → List (List String × Value) → List Char → Prop
  | nil {r : List Char} : KeyVals ('}' :: r) [] r
  | last {s t r : List Char} {kv : List String × Value} : KeyVal s kv t → wscn t = '}' :: r → KeyVals s [kv] r
  | cons {s t u r : List Char} {kv : List String × Value} {kvs : List (List String × Value)} :
      KeyVal s kv t → wscn t = ',' :: u → KeyVals (wscn u) kvs r → KeyVals s (kv :: kvs) r

inductive KeyVal : List Char → List String × Value → List Char → Prop
  | mk {s t u r : List Char} {k : List String} {v : Value} :
      Key s k t → ws t = '=' :: u → Val (ws u) v r → KeyVal s (k, v) r

end

inductive Expression where
  | keyval (key : List String) (v : Value)
  | table (key : List String)
  | arrayTable (key : List String)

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

structure State where
  root : List (String × Node)
  current : List String
  headers : Nat

def State.step (st : State) : Expression → Option State
  | .keyval k v => (within (fun ms => put st.headers ms k v) st.current st.root).map fun root => { st with root }
  | .table k => (underHeader defineTable k st.root).map fun root => ⟨root, k, st.headers + 1⟩
  | .arrayTable k => (underHeader appendTable k st.root).map fun root => ⟨root, k, st.headers + 1⟩

def build (es : List Expression) : Option Value :=
  (es.foldlM State.step ⟨[], [], 0⟩).map fun st => (Node.table .header st.root).toValue

def Text (cs : List Char) (v : Value) : Prop := ∃ es, Expressions cs es ∧ build es = some v

def Holds (b : ByteArray) (v : Value) : Prop := ∃ s, String.fromUTF8? b = some s ∧ Text s.toList v

mutual

def noNull : Value → Bool
  | .null => false
  | .array ⟨items⟩ => itemsNoNull items
  | .table members => membersNoNull members
  | _ => true

def itemsNoNull : List Value → Bool
  | [] => true
  | v :: rest => noNull v && itemsNoNull rest

def membersNoNull {lo : Option String} : Members lo → Bool
  | .nil => true
  | .cons _ _ v rest => noNull v && membersNoNull rest

end

end ExactJSON.TOML

end
