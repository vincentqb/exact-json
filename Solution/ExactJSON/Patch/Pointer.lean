module

public import ExactJSON.Patch.Spec

@[expose] public section

namespace ExactJSON

namespace Pointer

def readTokens : List Char → List Char → List String → Option (List String)
  | [], cur, acc => some (String.ofList cur.reverse :: acc).reverse
  | c :: cs, cur, acc =>
    if c = '/' then readTokens cs [] (String.ofList cur.reverse :: acc)
    else if c = '~' then
      match cs with
      | d :: ds =>
        if d = '0' then readTokens ds ('~' :: cur) acc
        else if d = '1' then readTokens ds ('/' :: cur) acc
        else none
      | [] => none
    else readTokens cs (c :: cur) acc

def parse? (s : String) : Option Pointer :=
  match s.toList with
  | [] => some ⟨[]⟩
  | c :: cs => if c = '/' then (readTokens cs [] []).map Pointer.mk else none

def refusal (s : String) : String :=
  if s.toList.head? = some '/' then "in which a ~ is followed by neither 0 nor 1"
  else "which is not empty and does not start with /"

end Pointer

end ExactJSON
