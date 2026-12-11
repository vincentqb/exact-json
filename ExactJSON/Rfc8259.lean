module

public import ExactJSON.Value

@[expose] public section

namespace ExactJSON

namespace Rfc8259

def Ws (cs : List Char) : Prop := ∀ c ∈ cs, c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r'

def Digits (ds : List Char) : Prop := ds ≠ [] ∧ ∀ c ∈ ds, c.isDigit = true

def Whole (ds : List Char) : Prop := Digits ds ∧ (ds.head? = some '0' → ds = ['0'])

inductive Fraction : List Char → Option (List Char) → Prop
  | none : Fraction [] none
  | some {ds : List Char} : Digits ds → Fraction ('.' :: ds) (some ds)

inductive Exponent : List Char → Option Int → Prop
  | none : Exponent [] none
  | plain {e : Char} {ds : List Char} : (e = 'e' ∨ e = 'E') → Digits ds → Exponent (e :: ds) (some (digitsValue ds))
  | plus {e : Char} {ds : List Char} : (e = 'e' ∨ e = 'E') → Digits ds →
      Exponent (e :: '+' :: ds) (some (digitsValue ds))
  | minus {e : Char} {ds : List Char} : (e = 'e' ∨ e = 'E') → Digits ds →
      Exponent (e :: '-' :: ds) (some (-(digitsValue ds : Int)))

def numberOf (negative : Bool) (whole : List Char) (fraction : Option (List Char)) (exponent : Option Int) : Value :=
  let m := digitsValue (whole ++ fraction.getD [])
  let n : Int := if negative then -(m : Int) else m
  match fraction, exponent with
  | none, none => .integer n
  | _, _ => .decimal (Decimal.normalize n (exponent.getD 0 - ((fraction.getD []).length : Int)))

def Number (cs : List Char) (v : Value) : Prop :=
  ∃ (negative : Bool) (whole f e : List Char) (fraction : Option (List Char)) (exponent : Option Int),
    cs = (if negative then ['-'] else []) ++ whole ++ f ++ e ∧ Whole whole ∧ Fraction f fraction ∧
      Exponent e exponent ∧ v = numberOf negative whole fraction exponent

def hexValue? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none

def hex4? (a b c d : Char) : Option Nat := do
  return (← hexValue? a) * 4096 + (← hexValue? b) * 256 + (← hexValue? c) * 16 + (← hexValue? d)

def unescape? : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | '/' => some '/'
  | 'b' => some '\x08'
  | 'f' => some '\x0c'
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

inductive Tree where
  | null
  | boolean (b : Bool)
  | number (v : Value)
  | string (units : List Nat)
  | array (items : List Tree)
  | object (members : List (List Nat × Tree))

def utf16 (c : Char) : List Nat :=
  if c.toNat < 0x10000 then [c.toNat]
  else [0xD800 + (c.toNat - 0x10000) / 0x400, 0xDC00 + (c.toNat - 0x10000) % 0x400]

inductive Units : List Char → List Nat → Prop
  | nil : Units [] []
  | plain {c : Char} {t : List Char} {us : List Nat} : 0x20 ≤ c.toNat → c ≠ '"' → c ≠ '\\' → Units t us →
      Units (c :: t) (utf16 c ++ us)
  | escape {e c : Char} {t : List Char} {us : List Nat} : unescape? e = some c → Units t us →
      Units ('\\' :: e :: t) (c.toNat :: us)
  | unicode {a b c d : Char} {u : Nat} {t : List Char} {us : List Nat} : hex4? a b c d = some u → Units t us →
      Units ('\\' :: 'u' :: a :: b :: c :: d :: t) (u :: us)

def Quoted (cs : List Char) (us : List Nat) : Prop := ∃ t, cs = '"' :: t ++ ['"'] ∧ Units t us

mutual

inductive Node : List Char → Tree → Prop
  | null : Node ['n', 'u', 'l', 'l'] .null
  | true : Node ['t', 'r', 'u', 'e'] (.boolean true)
  | false : Node ['f', 'a', 'l', 's', 'e'] (.boolean false)
  | number {cs : List Char} {v : Value} : Number cs v → Node cs (.number v)
  | string {cs : List Char} {us : List Nat} : Quoted cs us → Node cs (.string us)
  | emptyArray {w : List Char} : Ws w → Node ('[' :: w ++ [']']) (.array [])
  | array {a cs b : List Char} {xs : List Tree} : Ws a → Items cs xs → Ws b →
      Node ('[' :: a ++ cs ++ b ++ [']']) (.array xs)
  | emptyObject {w : List Char} : Ws w → Node ('{' :: w ++ ['}']) (.object [])
  | object {a cs b : List Char} {fs : List (List Nat × Tree)} : Ws a → Fields cs fs → Ws b →
      Node ('{' :: a ++ cs ++ b ++ ['}']) (.object fs)

inductive Items : List Char → List Tree → Prop
  | last {cs : List Char} {x : Tree} : Node cs x → Items cs [x]
  | cons {cs a b rest : List Char} {x : Tree} {xs : List Tree} : Node cs x → Ws a → Ws b → Items rest xs →
      Items (cs ++ a ++ ',' :: b ++ rest) (x :: xs)

inductive Fields : List Char → List (List Nat × Tree) → Prop
  | last {k a b cs : List Char} {us : List Nat} {x : Tree} : Quoted k us → Ws a → Ws b → Node cs x →
      Fields (k ++ a ++ ':' :: b ++ cs) [(us, x)]
  | cons {k a b cs c d rest : List Char} {us : List Nat} {x : Tree} {fs : List (List Nat × Tree)} : Quoted k us →
      Ws a → Ws b → Node cs x → Ws c → Ws d → Fields rest fs →
      Fields (k ++ a ++ ':' :: b ++ cs ++ c ++ ',' :: d ++ rest) ((us, x) :: fs)

end

def Plain (cs : List Char) (t : Tree) : Prop := ∃ a b c, cs = a ++ b ++ c ∧ Ws a ∧ Node b t ∧ Ws c

def decodeUtf16 : List Nat → Option (List Char)
  | [] => some []
  | u :: rest =>
    if 0xD800 ≤ u ∧ u < 0xDC00 then
      match rest with
      | l :: rest' =>
        if 0xDC00 ≤ l ∧ l < 0xE000 then
          (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (l - 0xDC00)) :: ·) <$> decodeUtf16 rest'
        else none
      | [] => none
    else if 0xDC00 ≤ u ∧ u < 0xE000 then none
    else (Char.ofNat u :: ·) <$> decodeUtf16 rest

mutual

inductive Faithful : Tree → Value → Prop
  | null : Faithful .null .null
  | boolean (b : Bool) : Faithful (.boolean b) (.boolean b)
  | number (v : Value) : Faithful (.number v) v
  | string {us : List Nat} {cs : List Char} : decodeUtf16 us = some cs → Faithful (.string us) (.string (String.ofList cs))
  | array {xs : List Tree} {vs : List Value} : FaithfulItems xs vs → Faithful (.array xs) (.array vs.toArray)
  | object {fs : List (List Nat × Tree)} {ms : List (String × Value)} {t : Members none} : FaithfulFields fs ms →
      t.toList.Perm ms → Faithful (.object fs) (.table t)

inductive FaithfulItems : List Tree → List Value → Prop
  | nil : FaithfulItems [] []
  | cons {x : Tree} {v : Value} {xs : List Tree} {vs : List Value} : Faithful x v → FaithfulItems xs vs →
      FaithfulItems (x :: xs) (v :: vs)

inductive FaithfulFields : List (List Nat × Tree) → List (String × Value) → Prop
  | nil : FaithfulFields [] []
  | cons {us : List Nat} {cs : List Char} {x : Tree} {v : Value} {fs : List (List Nat × Tree)}
      {ms : List (String × Value)} : decodeUtf16 us = some cs → Faithful x v → FaithfulFields fs ms →
      FaithfulFields ((us, x) :: fs) ((String.ofList cs, v) :: ms)

end

def Text (cs : List Char) (v : Value) : Prop := ∃ t, Plain cs t ∧ Faithful t v

mutual

/-- The strings of a tree, the names of its members included, are UTF-16 whose surrogates pair: `decodeUtf16` decodes
each. -/
inductive Paired : Tree → Prop
  | null : Paired .null
  | boolean (b : Bool) : Paired (.boolean b)
  | number (v : Value) : Paired (.number v)
  | string {us : List Nat} : (decodeUtf16 us).isSome → Paired (.string us)
  | array {xs : List Tree} : PairedItems xs → Paired (.array xs)
  | object {fs : List (List Nat × Tree)} : PairedFields fs → Paired (.object fs)

inductive PairedItems : List Tree → Prop
  | nil : PairedItems []
  | cons {x : Tree} {xs : List Tree} : Paired x → PairedItems xs → PairedItems (x :: xs)

inductive PairedFields : List (List Nat × Tree) → Prop
  | nil : PairedFields []
  | cons {us : List Nat} {x : Tree} {fs : List (List Nat × Tree)} : (decodeUtf16 us).isSome → Paired x →
      PairedFields fs → PairedFields ((us, x) :: fs)

end

end Rfc8259

end ExactJSON
