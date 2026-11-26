module

public import ExactJSON.Rfc8259

@[expose] public section

namespace ExactJSON

namespace Rfc8259

inductive Chars : List Char → List Char → Prop
  | nil : Chars [] []
  | plain {c : Char} {t held : List Char} : 0x20 ≤ c.toNat → c ≠ '"' → c ≠ '\\' → Chars t held →
      Chars (c :: t) (c :: held)
  | escape {e c : Char} {t held : List Char} : unescape? e = some c → Chars t held → Chars ('\\' :: e :: t) (c :: held)
  | unicode {a b c d : Char} {u : Nat} {t held : List Char} : hex4? a b c d = some u → (u < 0xD800 ∨ 0xE000 ≤ u) →
      Chars t held → Chars ('\\' :: 'u' :: a :: b :: c :: d :: t) (Char.ofNat u :: held)
  | surrogates {a b c d e f g h : Char} {high low : Nat} {t held : List Char} : hex4? a b c d = some high →
      0xD800 ≤ high → high < 0xDC00 → hex4? e f g h = some low → 0xDC00 ≤ low → low < 0xE000 → Chars t held →
      Chars ('\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: t)
        (Char.ofNat (0x10000 + (high - 0xD800) * 0x400 + (low - 0xDC00)) :: held)

def Str (cs : List Char) (s : String) : Prop :=
  ∃ t held, cs = '"' :: t ++ ['"'] ∧ Chars t held ∧ s = String.ofList held

mutual

inductive Val : List Char → Value → Prop
  | null : Val ['n', 'u', 'l', 'l'] .null
  | true : Val ['t', 'r', 'u', 'e'] (.boolean true)
  | false : Val ['f', 'a', 'l', 's', 'e'] (.boolean false)
  | number {cs : List Char} {v : Value} : Number cs v → Val cs v
  | string {cs : List Char} {s : String} : Str cs s → Val cs (.string s)
  | emptyArray {w : List Char} : Ws w → Val ('[' :: w ++ [']']) (.array #[])
  | array {a cs b : List Char} {vs : List Value} : Ws a → Elements cs vs → Ws b →
      Val ('[' :: a ++ cs ++ b ++ [']']) (.array vs.toArray)
  | emptyTable {w : List Char} : Ws w → Val ('{' :: w ++ ['}']) (.table #[])
  | table {a cs b : List Char} {ms sorted : List (String × Value)} : Ws a → Members cs ms → Ws b →
      sorted.Perm ms → (sorted.map (·.1)).Pairwise (· < ·) → Val ('{' :: a ++ cs ++ b ++ ['}']) (.table sorted.toArray)

inductive Elements : List Char → List Value → Prop
  | last {cs : List Char} {v : Value} : Val cs v → Elements cs [v]
  | cons {cs a b rest : List Char} {v : Value} {vs : List Value} : Val cs v → Ws a → Ws b → Elements rest vs →
      Elements (cs ++ a ++ ',' :: b ++ rest) (v :: vs)

inductive Members : List Char → List (String × Value) → Prop
  | last {k a b cs : List Char} {key : String} {v : Value} : Str k key → Ws a → Ws b → Val cs v →
      Members (k ++ a ++ ':' :: b ++ cs) [(key, v)]
  | cons {k a b cs c d rest : List Char} {key : String} {v : Value} {ms : List (String × Value)} : Str k key →
      Ws a → Ws b → Val cs v → Ws c → Ws d → Members rest ms →
      Members (k ++ a ++ ':' :: b ++ cs ++ c ++ ',' :: d ++ rest) ((key, v) :: ms)

end

def Strict (cs : List Char) (v : Value) : Prop := ∃ a b c, cs = a ++ b ++ c ∧ Ws a ∧ Val b v ∧ Ws c

end Rfc8259

end ExactJSON
