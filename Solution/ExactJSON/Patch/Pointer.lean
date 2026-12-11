module

public import ExactJSON.Patch.Spec

/-!
The parser of a JSON Pointer's text (RFC 6901, section 3). The text is empty, for the root, or each of its reference
tokens after a `/`. A token ends at the next `/`, and in it `~0` stands for `~` and `~1` for `/`; read from left to
right, as here, this undoes `~1` and then `~0`, as section 4 asks, so `~01` stands for `~1`. Any other `~` is refused,
as is a text that is not empty and does not start with `/`.
-/

@[expose] public section

namespace ExactJSON

namespace Pointer

/-- The reference tokens of the characters `cs` that follow a `/` of a pointer's text, after the tokens `acc`, last
first, and the characters `cur` of the token read so far, last first. A `/` ends a token, `~0` stands for `~`, `~1`
for `/`, and any other `~` is refused. -/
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

/-- The pointer whose text is `s`, if any: the root for the empty text, and else the tokens after its first `/`. -/
def parse? (s : String) : Option Pointer :=
  match s.toList with
  | [] => some ⟨[]⟩
  | c :: cs => if c = '/' then (readTokens cs [] []).map Pointer.mk else none

/-- Why the text `s` is not a pointer's text, when `parse? s` is none. -/
def refusal (s : String) : String :=
  if s.toList.head? = some '/' then "in which a ~ is followed by neither 0 nor 1"
  else "which is not empty and does not start with /"

end Pointer

end ExactJSON
