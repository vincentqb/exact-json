module

public import ExactJSON.Canonical
public import ExactJSON.Spelling
public import ExactJSON.Grammar

@[expose] public section

namespace ExactJSON

namespace Spelled

def Gap : Spelling → List Char → Prop
  | .any, w => Rfc8259.Ws w
  | .canonical, w => w = []

def Number : Spelling → List Char → Value → Prop
  | .any, cs, v => Rfc8259.Number cs v
  | .canonical, cs, v => ((∃ n, v = .integer n) ∨ (∃ d, v = .decimal d)) ∧ cs = (write v).toList

def Str : Spelling → List Char → String → Prop
  | .any, cs, s => Rfc8259.Str cs s
  | .canonical, cs, s => cs = (stringText s).toList

def Ordered : Spelling → List (String × Value) → List (String × Value) → Prop
  | .any, ms, sorted => sorted.Perm ms ∧ (sorted.map (·.1)).Pairwise (· < ·)
  | .canonical, ms, sorted => sorted = ms ∧ (sorted.map (·.1)).Pairwise (· < ·)

mutual

inductive Val (sp : Spelling) : List Char → Value → Prop
  | null : Val sp ['n', 'u', 'l', 'l'] .null
  | true : Val sp ['t', 'r', 'u', 'e'] (.boolean true)
  | false : Val sp ['f', 'a', 'l', 's', 'e'] (.boolean false)
  | number {cs : List Char} {v : Value} : Number sp cs v → Val sp cs v
  | string {cs : List Char} {s : String} : Str sp cs s → Val sp cs (.string s)
  | emptyArray {w : List Char} : Gap sp w → Val sp ('[' :: w ++ [']']) (.array #[])
  | array {a cs b : List Char} {vs : List Value} : Gap sp a → Elements sp cs vs → Gap sp b →
      Val sp ('[' :: a ++ cs ++ b ++ [']']) (.array vs.toArray)
  | emptyTable {w : List Char} : Gap sp w → Val sp ('{' :: w ++ ['}']) (.table #[])
  | table {a cs b : List Char} {ms sorted : List (String × Value)} : Gap sp a → Members sp cs ms → Gap sp b →
      Ordered sp ms sorted → Val sp ('{' :: a ++ cs ++ b ++ ['}']) (.table sorted.toArray)

inductive Elements (sp : Spelling) : List Char → List Value → Prop
  | last {cs : List Char} {v : Value} : Val sp cs v → Elements sp cs [v]
  | cons {cs a b rest : List Char} {v : Value} {vs : List Value} : Val sp cs v → Gap sp a → Gap sp b →
      Elements sp rest vs → Elements sp (cs ++ a ++ ',' :: b ++ rest) (v :: vs)

inductive Members (sp : Spelling) : List Char → List (String × Value) → Prop
  | last {k a b cs : List Char} {key : String} {v : Value} : Str sp k key → Gap sp a → Gap sp b → Val sp cs v →
      Members sp (k ++ a ++ ':' :: b ++ cs) [(key, v)]
  | cons {k a b cs c d rest : List Char} {key : String} {v : Value} {ms : List (String × Value)} : Str sp k key →
      Gap sp a → Gap sp b → Val sp cs v → Gap sp c → Gap sp d → Members sp rest ms →
      Members sp (k ++ a ++ ':' :: b ++ cs ++ c ++ ',' :: d ++ rest) ((key, v) :: ms)

end

def Text (sp : Spelling) (cs : List Char) (v : Value) : Prop :=
  ∃ a b c, cs = a ++ b ++ c ∧ Gap sp a ∧ Val sp b v ∧ Gap sp c

end Spelled

end ExactJSON
