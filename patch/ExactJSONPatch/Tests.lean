module

public import ExactJSONPatch.Solution
import SoftwareChallenge.Tests
meta import ExactJSONPatch.Solution
meta import SoftwareChallenge

open ExactJSON

public section

/-- The value of the JSON text, read within depth 1000; none when it is refused. -/
def json? (s : String) : Option Value := ((Value.reader 1000).run s.toUTF8).toOption

/-- The JSON text of the value of the JSON text, as ExactJSON renders it; none when it is refused. -/
def canonical (s : String) : Option String := (json? s).map Value.render

/-- The operations of the JSON Patch document, or why it is refused. -/
def readPatch (s : String) : Except String (Array Operation) :=
  match (Value.reader 1000).run s.toUTF8 with
  | .ok v => fromValue? v
  | .error e => .error e.text

/-- Why the JSON Patch document is refused; none when it is read. -/
def whyPatch (s : String) : Option String :=
  match readPatch s with
  | .ok _ => none
  | .error e => some e

/-- The JSON text of what the patch makes of the document; none when either is refused or the patch fails. -/
def applies (doc patch : String) : Option String := do
  return (← (← json? doc).patch (← (readPatch patch).toOption)).render

/-- The JSON text of the part of the document that the pointer's text points to; none when the text is not a
pointer's, or the document has no part there. -/
def pointsTo (doc pointer : String) : Option String := do
  return (← (← json? doc).at? (← Pointer.parse? pointer)).render

/-- The JSON text of what the merge patch makes of the target (RFC 7396); none when either is refused. -/
def merges (target patch : String) : Option String := do
  return ((← json? target).mergePatch (← json? patch)).render

/-- The JSON text of the diff of the values of two JSON texts, as a JSON Patch document; none when either is
refused. -/
def diffs (a b : String) : Option String := do
  return (toValue ((← json? a).diff (← json? b))).render

/-- Whether the diff of the values of two JSON texts patches the first into the second. -/
def diffPatches (a b : String) : Bool :=
  match json? a, json? b with
  | some v, some w => v.patch (v.diff w) == some w
  | _, _ => false

/-! ### JSON Pointer: the examples of RFC 6901, section 5, and refusals -/

/-- The document of RFC 6901, section 5. -/
def rfc6901 : String :=
  "{\"foo\": [\"bar\", \"baz\"], \"\": 0, \"a/b\": 1, \"c%d\": 2, \"e^f\": 3, \"g|h\": 4, \"i\\\\j\": 5, \
    \"k\\\"l\": 6, \" \": 7, \"m~n\": 8}"

#guard pointsTo rfc6901 "" == canonical rfc6901
#guard pointsTo rfc6901 "/foo" == some "[\"bar\",\"baz\"]"
#guard pointsTo rfc6901 "/foo/0" == some "\"bar\""
#guard pointsTo rfc6901 "/" == some "0"
#guard pointsTo rfc6901 "/a~1b" == some "1"
#guard pointsTo rfc6901 "/c%d" == some "2"
#guard pointsTo rfc6901 "/e^f" == some "3"
#guard pointsTo rfc6901 "/g|h" == some "4"
#guard pointsTo rfc6901 "/i\\j" == some "5"
#guard pointsTo rfc6901 "/k\"l" == some "6"
#guard pointsTo rfc6901 "/ " == some "7"
#guard pointsTo rfc6901 "/m~0n" == some "8"

-- Array indices (section 4): digits without a leading 0, of an item that is there; `-` names no item.
#guard pointsTo rfc6901 "/foo/1" == some "\"baz\""
#guard pointsTo rfc6901 "/foo/2" == none
#guard pointsTo rfc6901 "/foo/01" == none
#guard pointsTo rfc6901 "/foo/-" == none
#guard pointsTo rfc6901 "/foo/+1" == none
#guard pointsTo rfc6901 "/foo/0/x" == none
#guard pointsTo rfc6901 "/bar" == none
#guard pointsTo "[[1,2],[3,[4,5]]]" "/1/1/0" == some "4"

-- `~01` is `~1`, and `~10` is `/0`: `~1` is undone before `~0`. Any other `~` is refused, as is a text that is not
-- empty and does not start with `/`, such as a URI fragment.
#guard Pointer.parse? "" == some ⟨[]⟩
#guard Pointer.parse? "/" == some ⟨[""]⟩
#guard Pointer.parse? "//" == some ⟨["", ""]⟩
#guard Pointer.parse? "/~01" == some ⟨["~1"]⟩
#guard Pointer.parse? "/~10" == some ⟨["/0"]⟩
#guard Pointer.parse? "/a~1b/m~0n" == some ⟨["a/b", "m~n"]⟩
#guard Pointer.parse? "/é/😀" == some ⟨["é", "😀"]⟩
#guard Pointer.parse? "foo" == none
#guard Pointer.parse? "#/foo" == none
#guard Pointer.parse? "/~" == none
#guard Pointer.parse? "/~2" == none
#guard Pointer.parse? "/a~" == none
#guard Pointer.parse? "/~~0" == none
#guard (Pointer.text ⟨["a/b", "m~n", "", "~1"]⟩) == "/a~1b/m~0n//~01"
#guard (Pointer.parse? "/a~1b/m~0n//~01").map Pointer.text == some "/a~1b/m~0n//~01"

/-! ### JSON Patch: the examples of RFC 6902, appendix A -/

-- A.1. Adding an Object Member
#guard applies "{\"foo\": \"bar\"}" "[{\"op\": \"add\", \"path\": \"/baz\", \"value\": \"qux\"}]" ==
  canonical "{\"baz\": \"qux\", \"foo\": \"bar\"}"
-- A.2. Adding an Array Element
#guard applies "{\"foo\": [\"bar\", \"baz\"]}" "[{\"op\": \"add\", \"path\": \"/foo/1\", \"value\": \"qux\"}]" ==
  canonical "{\"foo\": [\"bar\", \"qux\", \"baz\"]}"
-- A.3. Removing an Object Member
#guard applies "{\"baz\": \"qux\", \"foo\": \"bar\"}" "[{\"op\": \"remove\", \"path\": \"/baz\"}]" ==
  canonical "{\"foo\": \"bar\"}"
-- A.4. Removing an Array Element
#guard applies "{\"foo\": [\"bar\", \"qux\", \"baz\"]}" "[{\"op\": \"remove\", \"path\": \"/foo/1\"}]" ==
  canonical "{\"foo\": [\"bar\", \"baz\"]}"
-- A.5. Replacing a Value
#guard applies "{\"baz\": \"qux\", \"foo\": \"bar\"}"
    "[{\"op\": \"replace\", \"path\": \"/baz\", \"value\": \"boo\"}]" ==
  canonical "{\"baz\": \"boo\", \"foo\": \"bar\"}"
-- A.6. Moving a Value
#guard applies "{\"foo\": {\"bar\": \"baz\", \"waldo\": \"fred\"}, \"qux\": {\"corge\": \"grault\"}}"
    "[{\"op\": \"move\", \"from\": \"/foo/waldo\", \"path\": \"/qux/thud\"}]" ==
  canonical "{\"foo\": {\"bar\": \"baz\"}, \"qux\": {\"corge\": \"grault\", \"thud\": \"fred\"}}"
-- A.7. Moving an Array Element
#guard applies "{\"foo\": [\"all\", \"grass\", \"cows\", \"eat\"]}"
    "[{\"op\": \"move\", \"from\": \"/foo/1\", \"path\": \"/foo/3\"}]" ==
  canonical "{\"foo\": [\"all\", \"cows\", \"eat\", \"grass\"]}"
-- A.8. Testing a Value: Success
#guard applies "{\"baz\": \"qux\", \"foo\": [\"a\", 2, \"c\"]}"
    "[{\"op\": \"test\", \"path\": \"/baz\", \"value\": \"qux\"},\
      {\"op\": \"test\", \"path\": \"/foo/1\", \"value\": 2}]" ==
  canonical "{\"baz\": \"qux\", \"foo\": [\"a\", 2, \"c\"]}"
-- A.9. Testing a Value: Error
#guard applies "{\"baz\": \"qux\"}" "[{\"op\": \"test\", \"path\": \"/baz\", \"value\": \"bar\"}]" == none
-- A.10. Adding a Nested Member Object
#guard applies "{\"foo\": \"bar\"}" "[{\"op\": \"add\", \"path\": \"/child\", \"value\": {\"grandchild\": {}}}]" ==
  canonical "{\"foo\": \"bar\", \"child\": {\"grandchild\": {}}}"
-- A.11. Ignoring Unrecognized Elements
#guard applies "{\"foo\": \"bar\"}" "[{\"op\": \"add\", \"path\": \"/baz\", \"value\": \"qux\", \"xyz\": 123}]" ==
  canonical "{\"foo\": \"bar\", \"baz\": \"qux\"}"
-- A.12. Adding to a Nonexistent Target
#guard applies "{\"foo\": \"bar\"}" "[{\"op\": \"add\", \"path\": \"/baz/bat\", \"value\": \"qux\"}]" == none
-- A.13. Invalid JSON Patch Document: the member `op` twice, which the JSON reader refuses.
#guard (whyPatch "[{\"op\": \"add\", \"path\": \"/baz\", \"value\": \"qux\", \"op\": \"remove\"}]").isSome
#guard applies "{\"foo\": \"bar\"}"
    "[{\"op\": \"add\", \"path\": \"/baz\", \"value\": \"qux\", \"op\": \"remove\"}]" == none
-- A.14. ~ Escape Ordering
#guard applies "{\"/\": 9, \"~1\": 10}" "[{\"op\": \"test\", \"path\": \"/~01\", \"value\": 10}]" ==
  canonical "{\"/\": 9, \"~1\": 10}"
-- A.15. Comparing Strings and Numbers
#guard applies "{\"/\": 9, \"~1\": 10}" "[{\"op\": \"test\", \"path\": \"/~01\", \"value\": \"10\"}]" == none
-- A.16. Adding an Array Value
#guard applies "{\"foo\": [\"bar\"]}" "[{\"op\": \"add\", \"path\": \"/foo/-\", \"value\": [\"abc\", \"def\"]}]" ==
  canonical "{\"foo\": [\"bar\", [\"abc\", \"def\"]]}"

-- Operations at the root: `add` and `replace` give their value, `remove` fails, `move` and `copy` to the root give the
-- part at their source, and `test` compares the whole document. `move` fails from the root elsewhere and from a part
-- into its own child, and leaves the document as it is to the place it is from. A failure fails the patch whole.
#guard applies "{\"a\": 1}" "[{\"op\": \"add\", \"path\": \"\", \"value\": [1]}]" == some "[1]"
#guard applies "{\"a\": 1}" "[{\"op\": \"replace\", \"path\": \"\", \"value\": null}]" == some "null"
#guard applies "{\"a\": 1}" "[{\"op\": \"remove\", \"path\": \"\"}]" == none
#guard applies "{\"a\": {\"b\": 2}}" "[{\"op\": \"copy\", \"from\": \"/a\", \"path\": \"\"}]" == some "{\"b\":2}"
#guard applies "{\"a\": {\"b\": 2}}" "[{\"op\": \"move\", \"from\": \"/a\", \"path\": \"\"}]" == some "{\"b\":2}"
#guard applies "{\"a\": {\"b\": 2}}" "[{\"op\": \"move\", \"from\": \"\", \"path\": \"/a\"}]" == none
#guard applies "{\"a\": {\"b\": 2}}" "[{\"op\": \"move\", \"from\": \"\", \"path\": \"\"}]" == some "{\"a\":{\"b\":2}}"
#guard applies "{\"a\": {\"b\": 2}}"
    "[{\"op\": \"move\", \"from\": \"/a\", \"path\": \"/a\"}]" == some "{\"a\":{\"b\":2}}"
#guard applies "{\"a\": {\"b\": 2}}" "[{\"op\": \"move\", \"from\": \"/a\", \"path\": \"/a/c\"}]" == none
#guard applies "{\"a\": {\"b\": 2}}" "[{\"op\": \"test\", \"path\": \"\", \"value\": {\"a\": {\"b\": 2}}}]" ==
  some "{\"a\":{\"b\":2}}"
#guard applies "{\"a\": 1}"
    "[{\"op\": \"add\", \"path\": \"/b\", \"value\": 2}, {\"op\": \"remove\", \"path\": \"/c\"}]" ==
  none
#guard applies "[1, 2]"
    "[{\"op\": \"add\", \"path\": \"/2\", \"value\": 3}, {\"op\": \"add\", \"path\": \"/0\", \"value\": 0}]" ==
  some "[0,1,2,3]"
#guard applies "[1, 2]" "[{\"op\": \"add\", \"path\": \"/3\", \"value\": 3}]" == none
#guard applies "[1, 2]" "[{\"op\": \"replace\", \"path\": \"/2\", \"value\": 3}]" == none
#guard applies "[1, 2]" "[{\"op\": \"copy\", \"from\": \"/0\", \"path\": \"/-\"}]" == some "[1,2,1]"
#guard applies "{\"a\": 1}" "[{\"op\": \"test\", \"path\": \"/a\", \"value\": 1.0}]" == none
#guard applies "[]" "[]" == some "[]"

-- What the reader of an operation refuses, and why. It reads the members that the `op` takes, and ignores the others.
#guard whyPatch "[{\"op\": \"add\", \"path\": \"/a\"}]" == some "[0]: missing key \"value\""
#guard whyPatch "[{\"op\": \"move\", \"path\": \"/a\"}]" == some "[0]: missing key \"from\""
#guard whyPatch "[{\"path\": \"/a\"}]" == some "[0]: missing key \"op\""
#guard whyPatch "[{\"op\": \"remove\"}]" == some "[0]: missing key \"path\""
#guard whyPatch "[{\"op\": \"foo\", \"path\": \"/a\"}]" ==
  some "[0]: op: expected add, remove, replace, move, copy or test, found string \"foo\""
#guard whyPatch "[{\"op\": 1, \"path\": \"/a\"}]" ==
  some "[0]: op: expected add, remove, replace, move, copy or test, found integer 1"
#guard whyPatch "[{\"op\": \"add\", \"path\": \"a\", \"value\": 1}]" ==
  some "[0]: path: expected a JSON Pointer, found string \"a\", which is not empty and does not start with /"
#guard whyPatch "[{\"op\": \"copy\", \"from\": \"/~2\", \"path\": \"/a\"}]" ==
  some "[0]: from: expected a JSON Pointer, found string \"/~2\", in which a ~ is followed by neither 0 nor 1"
#guard whyPatch "[{\"op\": \"add\", \"path\": 3, \"value\": 1}]" ==
  some "[0]: path: expected a JSON Pointer, found integer 3"
#guard whyPatch "[{\"op\": \"remove\", \"path\": \"/a\"}, 1]" ==
  some "[1]: expected a table (Operation), found integer 1"
#guard whyPatch "{\"op\": \"remove\", \"path\": \"/a\"}" ==
  some "expected an array, found table {\"op\":\"remove\",\"path\":\"/a\"}"
#guard (readPatch "[{\"op\": \"remove\", \"path\": \"/a\", \"value\": 1, \"from\": 2}]").toOption ==
  some #[.remove ⟨["a"]⟩]
#guard (readPatch "[{\"op\": \"move\", \"from\": \"/a~1b\", \"path\": \"/~0\", \"value\": 1}]").toOption ==
  some #[.move ⟨["a/b"]⟩ ⟨["~"]⟩]

/-! ### JSON Merge Patch: the examples of RFC 7396, section 3 and appendix A -/

#guard merges "{\"title\": \"Goodbye!\", \"author\": {\"givenName\": \"John\", \"familyName\": \"Doe\"}, \
    \"tags\": [\"example\", \"sample\"], \"content\": \"This will be unchanged\"}"
    "{\"title\": \"Hello!\", \"phoneNumber\": \"+01-123-456-7890\", \"author\": {\"familyName\": null}, \
    \"tags\": [\"example\"]}" ==
  canonical "{\"title\": \"Hello!\", \"author\": {\"givenName\": \"John\"}, \"tags\": [\"example\"], \
    \"content\": \"This will be unchanged\", \"phoneNumber\": \"+01-123-456-7890\"}"
#guard merges "{\"a\":\"b\"}" "{\"a\":\"c\"}" == canonical "{\"a\":\"c\"}"
#guard merges "{\"a\":\"b\"}" "{\"b\":\"c\"}" == canonical "{\"a\":\"b\",\"b\":\"c\"}"
#guard merges "{\"a\":\"b\"}" "{\"a\":null}" == canonical "{}"
#guard merges "{\"a\":\"b\",\"b\":\"c\"}" "{\"a\":null}" == canonical "{\"b\":\"c\"}"
#guard merges "{\"a\":[\"b\"]}" "{\"a\":\"c\"}" == canonical "{\"a\":\"c\"}"
#guard merges "{\"a\":\"c\"}" "{\"a\":[\"b\"]}" == canonical "{\"a\":[\"b\"]}"
#guard merges "{\"a\": {\"b\": \"c\"}}" "{\"a\": {\"b\": \"d\", \"c\": null}}" == canonical "{\"a\": {\"b\": \"d\"}}"
#guard merges "{\"a\": [{\"b\":\"c\"}]}" "{\"a\": [1]}" == canonical "{\"a\": [1]}"
#guard merges "[\"a\",\"b\"]" "[\"c\",\"d\"]" == canonical "[\"c\",\"d\"]"
#guard merges "{\"a\":\"b\"}" "[\"c\"]" == canonical "[\"c\"]"
#guard merges "{\"a\":\"foo\"}" "null" == canonical "null"
#guard merges "{\"a\":\"foo\"}" "\"bar\"" == canonical "\"bar\""
#guard merges "{\"e\":null}" "{\"a\":1}" == canonical "{\"e\":null,\"a\":1}"
#guard merges "[1,2]" "{\"a\":\"b\",\"c\":null}" == canonical "{\"a\":\"b\"}"
#guard merges "{}" "{\"a\":{\"bb\":{\"ccc\":null}}}" == canonical "{\"a\":{\"bb\":{}}}"

/-! ### The diff of two values -/

-- Tables, in the key order of the union of their keys: a `remove` for a key only in the first, an `add` for a key
-- only in the second, and the diff below a key in both; nothing where they are the same.
#guard diffs "{\"a\":1,\"b\":[1,2,{\"c\":3}],\"d\":true}" "{\"b\":[1,5],\"c\":4,\"d\":true}" ==
  some "[{\"op\":\"remove\",\"path\":\"/a\"},{\"op\":\"replace\",\"path\":\"/b/1\",\"value\":5},\
    {\"op\":\"remove\",\"path\":\"/b/2\"},{\"op\":\"add\",\"path\":\"/c\",\"value\":4}]"
#guard diffs "{\"a/b\":{\"m~n\":1}}" "{\"a/b\":{\"m~n\":2}}" ==
  some "[{\"op\":\"replace\",\"path\":\"/a~1b/m~0n\",\"value\":2}]"
#guard diffs "{}" "{\"b\":2,\"a\":1}" ==
  some "[{\"op\":\"add\",\"path\":\"/a\",\"value\":1},{\"op\":\"add\",\"path\":\"/b\",\"value\":2}]"
#guard diffs "{\"b\":2,\"a\":1}" "{}" ==
  some "[{\"op\":\"remove\",\"path\":\"/a\"},{\"op\":\"remove\",\"path\":\"/b\"}]"
-- Arrays: the diff below each index up to the shorter length, then a `remove` of each further item of the first,
-- from the highest index down, or an `add` of each further item of the second, in increasing order.
#guard diffs "[1,2,3,4]" "[1]" ==
  some "[{\"op\":\"remove\",\"path\":\"/3\"},{\"op\":\"remove\",\"path\":\"/2\"},{\"op\":\"remove\",\"path\":\"/1\"}]"
#guard diffs "[1]" "[0,1,2]" ==
  some "[{\"op\":\"replace\",\"path\":\"/0\",\"value\":0},{\"op\":\"add\",\"path\":\"/1\",\"value\":1},\
    {\"op\":\"add\",\"path\":\"/2\",\"value\":2}]"
#guard diffs "[[1,[2]]]" "[[1,[3]]]" == some "[{\"op\":\"replace\",\"path\":\"/0/1/0\",\"value\":3}]"
-- Any other two values: nothing when they are the same, and else the second in place of the first, at the root.
#guard diffs "{\"a\":[1]}" "{\"a\":[1]}" == some "[]"
#guard diffs "1" "1.0" == some "[{\"op\":\"replace\",\"path\":\"\",\"value\":1.0}]"
#guard diffs "[1]" "{\"0\":1}" == some "[{\"op\":\"replace\",\"path\":\"\",\"value\":{\"0\":1}}]"
#guard diffs "{\"a\":null}" "{\"a\":{}}" == some "[{\"op\":\"replace\",\"path\":\"/a\",\"value\":{}}]"

/-- The documents of the examples of RFC 6902, appendix A, and RFC 7396, appendix A, each with what its patch makes
of it. -/
def rfcPairs : List (String × String) := [
  ("{\"foo\": \"bar\"}", "{\"baz\": \"qux\", \"foo\": \"bar\"}"),
  ("{\"foo\": [\"bar\", \"baz\"]}", "{\"foo\": [\"bar\", \"qux\", \"baz\"]}"),
  ("{\"baz\": \"qux\", \"foo\": \"bar\"}", "{\"foo\": \"bar\"}"),
  ("{\"foo\": [\"bar\", \"qux\", \"baz\"]}", "{\"foo\": [\"bar\", \"baz\"]}"),
  ("{\"baz\": \"qux\", \"foo\": \"bar\"}", "{\"baz\": \"boo\", \"foo\": \"bar\"}"),
  ("{\"foo\": {\"bar\": \"baz\", \"waldo\": \"fred\"}, \"qux\": {\"corge\": \"grault\"}}",
    "{\"foo\": {\"bar\": \"baz\"}, \"qux\": {\"corge\": \"grault\", \"thud\": \"fred\"}}"),
  ("{\"foo\": [\"all\", \"grass\", \"cows\", \"eat\"]}", "{\"foo\": [\"all\", \"cows\", \"eat\", \"grass\"]}"),
  ("{\"baz\": \"qux\", \"foo\": [\"a\", 2, \"c\"]}", "{\"baz\": \"qux\", \"foo\": [\"a\", 2, \"c\"]}"),
  ("{\"foo\": \"bar\"}", "{\"foo\": \"bar\", \"child\": {\"grandchild\": {}}}"),
  ("{\"/\": 9, \"~1\": 10}", "{\"/\": 9, \"~1\": 10}"),
  ("{\"foo\": [\"bar\"]}", "{\"foo\": [\"bar\", [\"abc\", \"def\"]]}"),
  ("{\"a\":\"b\"}", "{\"a\":\"c\"}"),
  ("{\"a\":\"b\"}", "{\"a\":\"b\",\"b\":\"c\"}"),
  ("{\"a\":\"b\"}", "{}"),
  ("{\"a\":\"b\",\"b\":\"c\"}", "{\"b\":\"c\"}"),
  ("{\"a\":[\"b\"]}", "{\"a\":\"c\"}"),
  ("{\"a\":\"c\"}", "{\"a\":[\"b\"]}"),
  ("{\"a\": {\"b\": \"c\"}}", "{\"a\": {\"b\": \"d\"}}"),
  ("{\"a\": [{\"b\":\"c\"}]}", "{\"a\": [1]}"),
  ("[\"a\",\"b\"]", "[\"c\",\"d\"]"),
  ("{\"a\":\"b\"}", "[\"c\"]"),
  ("{\"a\":\"foo\"}", "null"),
  ("{\"a\":\"foo\"}", "\"bar\""),
  ("{\"e\":null}", "{\"e\":null,\"a\":1}"),
  ("[1,2]", "{\"a\":\"b\"}"),
  ("{}", "{\"a\":{\"bb\":{}}}")]

#guard rfcPairs.all fun (a, b) => diffPatches a b && diffPatches b a && diffPatches a a

/-! ### Random values -/

/-- Fails with the message unless the condition holds. -/
def expect (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)

/-- The state after `s` of a linear congruential generator, with Knuth's constants for MMIX. -/
def nextSeed (s : Nat) : Nat := (6364136223846793005 * s + 1442695040888963407) % 2 ^ 64

/-- A number below `n`, for `n > 0`, from the generator's next state. -/
def draw (n : Nat) : StateM Nat Nat := modifyGet fun s => let s := nextSeed s; (s / 2 ^ 33 % n, s)

/-- The keys of random tables: few, so that two tables share keys, and some that a pointer's text escapes. -/
def randomKeys : Array String := #["a", "b", "c", "", "~", "/", "a/b", "~1"]

/-- The scalars of random values, among them numbers that are not the same value, as `1` and `1.0`. -/
def randomScalars : Array Value :=
  #[.null, .boolean true, .boolean false, .integer 0, .integer 1, .integer (-7), .string "", .string "x",
    (json? "1.0").getD .null, (json? "1.5e300").getD .null]

/-- A random scalar. -/
def randomScalar : StateM Nat Value := return randomScalars[← draw randomScalars.size]!

/-- A random value nested at most `d` deep: below `d`, an array or a table two times in three. -/
def randomValue : Nat → StateM Nat Value
  | 0 => randomScalar
  | d + 1 => do
    match ← draw 3 with
    | 0 => return .array (← (List.range (← draw 6)).mapM fun _ => randomValue d).toArray
    | 1 => return Value.tableOf (← (List.range (← draw 6)).mapM fun _ => return (randomKeys[← draw randomKeys.size]!,
      ← randomValue d))
    | _ => randomScalar

/-- A random change of `v`, at most `d` deep: some of its parts changed, taken away or added to, or replaced. -/
def mutate : Nat → Value → StateM Nat Value
  | 0, v => return v
  | d + 1, v => do
    if (← draw 8) == 0 then return (← randomValue d)
    match v with
    | .array ⟨xs⟩ =>
      let xs ← xs.mapM fun x => do if (← draw 2) == 0 then mutate d x else return x
      match ← draw 3 with
      | 0 => return .array ⟨xs.dropLast⟩
      | 1 => return .array ⟨xs ++ [← randomValue d]⟩
      | _ => return .array ⟨xs⟩
    | .table ms =>
      let members ← ms.toList.filterMapM fun (k, u) => do
        match ← draw 4 with
        | 0 => return none
        | 1 | 2 => return some (k, ← mutate d u)
        | _ => return some (k, u)
      let added ← if (← draw 2) == 0 then pure [(randomKeys[← draw randomKeys.size]!, ← randomValue d)] else pure []
      return Value.tableOf (members ++ added)
    | _ => if (← draw 2) == 0 then randomScalar else return v

/-- The tokens of a random place in `v`, at most `d` deep, where `v` has a part. -/
def randomPlace : Nat → Value → StateM Nat (List String)
  | 0, _ => return []
  | d + 1, v => do
    if (← draw 4) == 0 then return []
    match v with
    | .array ⟨xs⟩ =>
      if xs.isEmpty then return []
      let i ← draw xs.length
      return toString i :: (← randomPlace d xs[i]!)
    | .table ms =>
      let l := ms.toList
      if l.isEmpty then return []
      let m := l[← draw l.length]!
      return m.1 :: (← randomPlace d m.2)
    | _ => return []

/-- A random operation, of pointers to random places in `v`. -/
def randomOperation (v : Value) : StateM Nat Operation := do
  let p : Pointer := ⟨← randomPlace 4 v⟩
  let q : Pointer := ⟨← randomPlace 4 v⟩
  match ← draw 6 with
  | 0 => return .add p (← randomValue 2)
  | 1 => return .remove p
  | 2 => return .replace p (← randomValue 2)
  | 3 => return .move p q
  | 4 => return .copy p q
  | _ => return .test p (← randomValue 1)

/-- The structural diff, computed another way, for comparison: with `fuel` above the depth of `a`, it compares two
arrays index by index, and two tables key by key in the sorted union of their keys, looking each key up in both. -/
def naiveDiff : (fuel : Nat) → Value → Value → List Operation
  | 0, a, b => if a = b then [] else [.replace ⟨[]⟩ b]
  | fuel + 1, a, b =>
    if a = b then [] else
    match a, b with
    | .array ⟨xs⟩, .array ⟨ys⟩ =>
      ((List.range (min xs.length ys.length)).flatMap fun i =>
        (naiveDiff fuel xs[i]! ys[i]!).map (·.under ⟨[toString i]⟩)) ++
      (((List.range xs.length).drop ys.length).reverse.map fun i => .remove ⟨[toString i]⟩) ++
      ((List.range ys.length).drop xs.length).map fun i => .add ⟨[toString i]⟩ ys[i]!
    | .table ms, .table ns =>
      let union := (((ms.toList ++ ns.toList).map (·.1)).mergeSort fun k l => decide (k ≤ l)).eraseDups
      union.flatMap fun k =>
        match a.get? k, b.get? k with
        | some u, some v => (naiveDiff fuel u v).map (·.under ⟨[k]⟩)
        | some _, none => [.remove ⟨[k]⟩]
        | none, some v => [.add ⟨[k]⟩ v]
        | none, none => []
    | _, _ => [.replace ⟨[]⟩ b]

/-- The operations of the patch, written as a JSON Patch document and read back. -/
def readBack (ops : Array Operation) : Option (Array Operation) := (readPatch (toValue ops).render).toOption

/-- Random values and their random changes: the diff patches each into the other, is empty for a value and itself,
is the structural diff, and is read back from its text; and the diff of a value with a part replaced is the diff of
the part, below its place. -/
@[tests] def randomDiffs : IO Unit := do
  let mut seed := 20261209
  for i in List.range 10000 do
    let ((a, b, ts, y), next) := (do
      let a ← randomValue 4
      let b ← if i % 4 == 0 then randomValue 4 else mutate 4 a
      return (a, b, ← randomPlace 4 a, ← randomValue 2) : StateM Nat _).run seed
    seed := next
    let shown := s!"{a.render} and {b.render}"
    SoftwareChallenge.holds (diff_patch a b) s!"diff_patch of {shown}"
    SoftwareChallenge.holds (diff_patch b a) s!"diff_patch of {b.render} and {a.render}"
    SoftwareChallenge.holds (diff_self a) s!"diff_self of {a.render}"
    expect (a.diff b == (naiveDiff (a.depth + 1) a b).toArray) s!"the diff of {shown} is not the structural one"
    expect (readBack (a.diff b) == some (a.diff b)) s!"the diff of {shown} is not read back from its text"
    match hx : a.at? ⟨ts⟩, hb : a.replace? ⟨ts⟩ y with
    | some x, some c =>
      SoftwareChallenge.holds (diff_local a c x y ⟨ts⟩ hx hb)
        s!"diff_local of {a.render} at {(Pointer.mk ts).text} with {y.render}"
    | _, _ => throw (IO.userError s!"{a.render} has no part at {(Pointer.mk ts).text}")

/-- Random pointers and operations: a pointer's text parses as the pointer, an operation's table reads as the
operation, and the view of what the operation reads is the operation's. -/
@[tests] def randomOperations : IO Unit := do
  let mut seed := 6902
  for _ in List.range 4000 do
    let ((a, w), next) := (do
      let v ← randomValue 4
      return (← randomOperation v, ← mutate 2 (toValue (← randomOperation v))) : StateM Nat _).run seed
    seed := next
    let p := match a with
      | .add p _ | .remove p | .replace p _ | .test p _ => p
      | .move f _ | .copy f _ => f
    SoftwareChallenge.holds ((pointer_parse p.text p).mpr rfl) s!"pointer_parse of {p.text}"
    SoftwareChallenge.holds (congrArg Except.toOption ((lawful_operation.1 a (toValue a)).mpr (lawful_operation.2.1 a)))
      s!"lawful_operation of {(toValue a).render}"
    SoftwareChallenge.holds (view_operation w) s!"view_operation of {w.render}"
    expect (readBack #[a] == some #[a]) s!"{(toValue a).render} is not read back from its text"

/-- Random patches of random operations, of which more than a quarter apply: a patch applies its operations in
turn, and the diff of what it makes with what it was made of undoes it. -/
@[tests] def randomPatches : IO Unit := do
  let mut seed := 7396
  let mut applied := 0
  for _ in List.range 4000 do
    let ((v, ops), next) := (do
      let v ← randomValue 4
      let n ← draw 4
      return (v, (← (List.range n).mapM fun _ => randomOperation v).toArray) : StateM Nat _).run seed
    seed := next
    let inTurn := ops.toList.foldlM (fun v op => op.apply v) v
    expect (v.patch ops == inTurn) s!"the patch {(toValue ops).render} of {v.render}"
    if let some w := v.patch ops then
      applied := applied + 1
      expect (v.patch (ops ++ w.diff v) == some v) s!"the patch {(toValue ops).render} of {v.render}, undone"
  expect (applied > 1000) s!"only {applied} of the random patches apply"

/-- Values of 10⁵ items and of 10⁵ members are diffed, and the diff of values nested 1000 deep is one operation at
the place where they differ. -/
@[tests] def largeDiffs : IO Unit := do
  let n := 100000
  let xs := (List.range n).map fun (i : Nat) => Value.integer i
  let ys := (List.range n).map fun (i : Nat) => Value.integer (if i % 1000 == 0 then -1 else i)
  expect ((Value.array xs.toArray).diff (.array ys.toArray) ==
    ((List.range (n / 1000)).map fun j => Operation.replace ⟨[toString (1000 * j)]⟩ (.integer (-1))).toArray)
    "the arrays of 10⁵ items"
  expect ((Value.array xs.toArray).diff (.array (xs.take 10).toArray) ==
    ((List.range (n - 10)).reverse.map fun i => Operation.remove ⟨[toString (i + 10)]⟩).toArray) "the shorter array"
  expect ((Value.array xs.toArray).diff (.array xs.toArray) == #[]) "the array and itself"
  let ms := (List.range n).map fun (i : Nat) => (s!"k{i}", Value.integer i)
  let ns := (List.range n).filterMap fun (i : Nat) =>
    if i % 3 == 0 then none else some (s!"k{i}", Value.integer (if i % 3 == 1 then i else -(i : Int)))
  let sorted := ((List.range n).map fun i => s!"k{i}").mergeSort fun k l => decide (k ≤ l)
  let expected := sorted.filterMap fun k =>
    let i := (k.drop 1).toNat!
    if i % 3 == 0 then some (Operation.remove ⟨[k]⟩)
    else if i % 3 == 1 then none
    else some (Operation.replace ⟨[k]⟩ (.integer (-(i : Int))))
  expect ((Value.tableOf ms).diff (Value.tableOf ns) == expected.toArray) "the tables of 10⁵ members"
  expect ((Value.tableOf ms).diff (Value.tableOf ms) == #[]) "the table and itself"
  let nested (k : Nat) (v : Value) : Value := (List.range k).foldl (fun v _ => .array #[v]) v
  expect ((nested 1000 (.integer 1)).diff (nested 1000 (.integer 2)) ==
    #[.replace ⟨List.replicate 1000 "0"⟩ (.integer 2)]) "the values nested 1000 deep"
  let small := (List.range 2000).map fun (i : Nat) => Value.integer i
  let a := Value.array small.toArray
  let b := Value.array ((small.mapIdx fun i v => if i % 7 == 0 then .null else v).take 1500).toArray
  SoftwareChallenge.holds (diff_patch a b) "diff_patch of arrays of 2000 and 1500 items"
  SoftwareChallenge.holds (diff_patch b a) "diff_patch of arrays of 1500 and 2000 items"
  SoftwareChallenge.holds (diff_patch (Value.tableOf (ms.take 2000)) (Value.tableOf (ns.take 2000)))
    "diff_patch of tables of 2000 members"

def main := SoftwareChallenge.testsMain
