module

import ExactTOML.Solution
import ExactJSON.ShapesDerived
import SoftwareChallenge.Tests
meta import ExactTOML.Solution
meta import ExactJSON.ShapesDerived
meta import SoftwareChallenge

open ExactJSON ExactJSON.TOML

public section

/-- The JSON text of the table that the TOML text holds, read within depth `d`; none when it is refused. -/
def readsWithin (d : Nat) (s : String) : Option String := (read d s.toUTF8).toOption.map Value.render

/-- The JSON text of the table that the TOML text holds, read within depth 1000; none when it is refused. -/
def reads (s : String) : Option String := readsWithin 1000 s

/-- Why the bytes are refused within depth `d`; none when they are read. -/
def whyWithin (d : Nat) (b : ByteArray) : Option String :=
  match read d b with
  | .ok _ => none
  | .error e => some e.text

/-- Why the bytes are refused, as `exacttoml` writes it; none when they are read. -/
def why (b : ByteArray) : Option String := whyWithin 1000 b

/-- `n` copies of `s`. -/
def copies (n : Nat) (s : String) : String := String.join (List.replicate n s)

-- Texts: empty, comments, blank lines, white space around expressions, CR LF, and no newline at the end.
#guard reads "" == some "{}"
#guard reads "# only a comment\n" == some "{}"
#guard reads "a = 1\n" == some "{\"a\":1}"
#guard reads "a = 1" == some "{\"a\":1}"
#guard reads "a = 1\r\nb = 2\r\n" == some "{\"a\":1,\"b\":2}"
#guard reads "a = 1 # trailing\n" == some "{\"a\":1}"
#guard reads "  a = 1\n" == some "{\"a\":1}"
#guard reads "\ta\t=\t1\t\n" == some "{\"a\":1}"
#guard reads "a = 1\n\n\n# x\n\nb = 2\n" == some "{\"a\":1,\"b\":2}"
#guard reads "#\ta tab in a comment\n" == some "{}"
#guard reads "a = 1 b = 2\n" == none
#guard reads "a = 1\rb = 2\n" == none

-- Basic and literal strings, on one line.
#guard reads "a = \"x\"\n" == some "{\"a\":\"x\"}"
#guard reads "a = \"\"\n" == some "{\"a\":\"\"}"
#guard reads "a = 'C:\\path'\n" == some "{\"a\":\"C:\\\\path\"}"
#guard reads "a = ''\n" == some "{\"a\":\"\"}"
#guard reads "a = \"x\ty\"\n" == some "{\"a\":\"x\\ty\"}"
#guard reads "a = \"\uFEFF\"\n" == some "{\"a\":\"\uFEFF\"}"
#guard reads "a = \"x\ny\"\n" == none
#guard reads "a = 'x\ny'\n" == none
#guard reads "a = \"abc\n" == none
#guard reads "a = 'x\x01'\n" == none
#guard reads "a = 'x'y'\n" == none

-- Escapes: the short ones, `\e`, `\xHH`, `\uHHHH` and `\UHHHHHHHH`; surrogates, code points past U+10FFFF, unknown
-- escapes, short escapes and raw control characters are refused.
#guard reads "a = \"\\b\\t\\n\\f\\r\\\"\\\\\\e\"\n" == some "{\"a\":\"\\b\\t\\n\\f\\r\\\"\\\\\\u001b\"}"
#guard reads "a = \"\\x41\\xe9\\xD8\\u00E9\\U0001F600\"\n" == some "{\"a\":\"AéØé😀\"}"
#guard reads "a = \"\\u0000\"\n" == some "{\"a\":\"\\u0000\"}"
#guard reads "a = \"\\uD800\"\n" == none
#guard reads "a = \"\\uDFFF\"\n" == none
#guard reads "a = \"\\U0000D800\"\n" == none
#guard reads "a = \"\\U00110000\"\n" == none
#guard reads "a = \"\\q\"\n" == none
#guard reads "a = \"\\x4\"\n" == none
#guard reads "a = \"\\u12\"\n" == none
#guard reads "a = \"\\ \"\n" == none
#guard reads "a = \"x\x01y\"\n" == none
#guard reads "a = \"x\x7fy\"\n" == none

-- Multi-line strings: the newline after the delimiter, CR LF as LF, a backslash that ends a line, quotes in the text,
-- and closing runs of four and five quotes; six are refused.
#guard reads "a = \"\"\"\nline1\nline2\"\"\"\n" == some "{\"a\":\"line1\\nline2\"}"
#guard reads "a = '''\nx\ny'''\n" == some "{\"a\":\"x\\ny\"}"
#guard reads "a = \"\"\"\r\nx\r\ny\"\"\"\n" == some "{\"a\":\"x\\ny\"}"
#guard reads "a = '''\r\nx\r\ny'''\n" == some "{\"a\":\"x\\ny\"}"
#guard reads "a = \"\"\"x \\\n   y\"\"\"\n" == some "{\"a\":\"x y\"}"
#guard reads "a = \"\"\"a\\   \n\n  b\"\"\"\n" == some "{\"a\":\"ab\"}"
#guard reads "a = \"\"\"\\\n\n  \\\n  x\"\"\"\n" == some "{\"a\":\"x\"}"
#guard reads "a = \"\"\"x\"\"\"\"\n" == some "{\"a\":\"x\\\"\"}"
#guard reads "a = \"\"\"x\"\"\"\"\"\n" == some "{\"a\":\"x\\\"\\\"\"}"
#guard reads "a = \"\"\"x\"\"\"\"\"\"\n" == none
#guard reads "a = '''x''''\n" == some "{\"a\":\"x'\"}"
#guard reads "a = '''x'''''\n" == some "{\"a\":\"x''\"}"
#guard reads "a = '''x''''''\n" == none
#guard reads "a = \"\"\"a \"b\" c\"\"\"\n" == some "{\"a\":\"a \\\"b\\\" c\"}"
#guard reads "a = \"\"\"a \"\"b\"\" c\"\"\"\n" == some "{\"a\":\"a \\\"\\\"b\\\"\\\" c\"}"
#guard reads "a = '''a 'b' ''c'' d'''\n" == some "{\"a\":\"a 'b' ''c'' d\"}"
#guard reads "a = \"\"\"\\e\\x41\"\"\"\n" == some "{\"a\":\"\\u001bA\"}"
#guard reads "a = '''\\e'''\n" == some "{\"a\":\"\\\\e\"}"
#guard reads "a = \"\"\"x\x01\"\"\"\n" == none
#guard reads "a = \"\"\"x\"\n" == none
#guard reads "a = \"\"\"\"\"\"\n" == some "{\"a\":\"\"}"

-- Keys: bare, quoted, empty when quoted, dotted, with white space around the dots; a bare key is ASCII.
#guard reads "a-b_c1 = 1\n" == some "{\"a-b_c1\":1}"
#guard reads "1234 = 1\n" == some "{\"1234\":1}"
#guard reads "\"a b\" = 1\n'c d' = 2\n" == some "{\"a b\":1,\"c d\":2}"
#guard reads "\"\" = 1\n" == some "{\"\":1}"
#guard reads "'' = 1\n" == some "{\"\":1}"
#guard reads "a.b.c = 1\n" == some "{\"a\":{\"b\":{\"c\":1}}}"
#guard reads "a . b\t.\tc = 1\n" == some "{\"a\":{\"b\":{\"c\":1}}}"
#guard reads "a.\"b.c\" = 1\n" == some "{\"a\":{\"b.c\":1}}"
#guard reads "3.14 = 1\n" == some "{\"3\":{\"14\":1}}"
#guard reads "\"\\u00e9\" = 1\n" == some "{\"é\":1}"
#guard reads "a.b = 1\na.c = 2\n" == some "{\"a\":{\"b\":1,\"c\":2}}"
#guard reads "é = 1\n" == none
#guard reads "a =\n" == none
#guard reads "= 1\n" == none
#guard reads "a 1\n" == none
#guard reads "a. = 1\n" == none
#guard reads ".a = 1\n" == none
#guard reads "a..b = 1\n" == none
#guard reads "\"a\nb\" = 1\n" == none

-- Keys defined twice, and dotted keys that extend values.
#guard reads "a = 1\na = 2\n" == none
#guard reads "\"a\" = 1\na = 2\n" == none
#guard reads "a = 1\na.b = 2\n" == none
#guard reads "a.b = 1\na = 2\n" == none
#guard reads "a.b = 1\na.b = 2\n" == none

-- Integers: signs, underscores between digits, hexadecimal, octal and binary, and any size.
#guard reads "a = +99\nb = -17\nc = 0\nd = +0\ne = -0\n" == some "{\"a\":99,\"b\":-17,\"c\":0,\"d\":0,\"e\":0}"
#guard reads "a = 1_000\nb = 5_349_221\n" == some "{\"a\":1000,\"b\":5349221}"
#guard reads "a = 0xDEADBEEF\nb = 0xdead_beef\nc = 0o755\nd = 0b1101_0110\ne = 0x0\nf = 0o0_1\n" ==
  some "{\"a\":3735928559,\"b\":3735928559,\"c\":493,\"d\":214,\"e\":0,\"f\":1}"
#guard reads "a = 123456789012345678901234567890\n" == some "{\"a\":123456789012345678901234567890}"
#guard reads "a = -123456789012345678901234567890\n" == some "{\"a\":-123456789012345678901234567890}"

-- Integers refused: leading zeros, stray underscores, empty or signed prefixes, upper-case prefixes, and digits out of
-- the base.
#guard reads "a = 01\n" == none
#guard reads "a = 00\n" == none
#guard reads "a = -01\n" == none
#guard reads "a = 1__0\n" == none
#guard reads "a = _1\n" == none
#guard reads "a = 1_\n" == none
#guard reads "a = 0x\n" == none
#guard reads "a = 0x_1\n" == none
#guard reads "a = 0xG\n" == none
#guard reads "a = +0x1\n" == none
#guard reads "a = -0o7\n" == none
#guard reads "a = 0X1\n" == none
#guard reads "a = 0b2\n" == none
#guard reads "a = 0o8\n" == none

-- Floats as exact decimals: fractions, exponents, underscores, zeros of either sign, which are both 0.0, and exponents
-- past what binary floats hold.
#guard reads "a = 3.1415\nb = -0.01\nc = 5e+22\nd = 1e06\ne = -2E-2\nf = 6.626e-34\n" ==
  some "{\"a\":3.1415,\"b\":-1e-2,\"c\":5e22,\"d\":1e6,\"e\":-2e-2,\"f\":6626e-37}"
#guard reads "a = 224_617.445_991_228\n" == some "{\"a\":224617.445991228}"
#guard reads "a = -0.0\nb = +0.0\nc = 0e0\nd = -0e0\n" == some "{\"a\":0.0,\"b\":0.0,\"c\":0.0,\"d\":0.0}"
#guard (read 64 "a = -0.0\n".toUTF8).toOption == some (.tableOf [("a", .decimal ⟨0, 0, by decide⟩)])
#guard reads "a = 0.1\nb = 1.000\nc = 12.5e-1\nd = 1e1000\ne = 1e-1000\n" ==
  some "{\"a\":0.1,\"b\":1.0,\"c\":1.25,\"d\":1e1000,\"e\":1e-1000}"
#guard reads "a = 0.0_1\n" == some "{\"a\":1e-2}"

-- Floats refused: inf and nan, a missing whole or fraction part, an empty exponent, and stray underscores.
#guard reads "a = inf\n" == none
#guard reads "a = +inf\n" == none
#guard reads "a = -inf\n" == none
#guard reads "a = nan\n" == none
#guard reads "a = +nan\n" == none
#guard reads "a = -nan\n" == none
#guard reads "a = .7\n" == none
#guard reads "a = 7.\n" == none
#guard reads "a = 3.e+20\n" == none
#guard reads "a = 1e\n" == none
#guard reads "a = 1e+\n" == none
#guard reads "a = 1.2.3\n" == none
#guard reads "a = 1e_1\n" == none
#guard reads "a = 1_.0\n" == none
#guard reads "a = 1._0\n" == none
#guard reads "a = 03.14\n" == none

-- Booleans.
#guard reads "a = true\nb = false\n" == some "{\"a\":true,\"b\":false}"
#guard reads "a = True\n" == none
#guard reads "a = tru\n" == none
#guard reads "a = falsey\n" == none

-- Offset date-times: `T`, `t` or a space, `Z` or `z`, offsets, fractions cut after nine digits, second 60, and seconds
-- left out.
#guard reads "a = 1979-05-27T07:32:00Z\n" == some "{\"a\":\"1979-05-27T07:32:00Z\"}"
#guard reads "a = 1979-05-27t07:32:00z\n" == some "{\"a\":\"1979-05-27T07:32:00Z\"}"
#guard reads "a = 1979-05-27 07:32:00Z\n" == some "{\"a\":\"1979-05-27T07:32:00Z\"}"
#guard reads "a = 1979-05-27T00:32:00-07:00\nb = 1979-05-27T00:32:00+05:30\n" ==
  some "{\"a\":\"1979-05-27T00:32:00-07:00\",\"b\":\"1979-05-27T00:32:00+05:30\"}"
#guard reads "a = 1979-05-27T07:32:00-00:00\n" == some "{\"a\":\"1979-05-27T07:32:00Z\"}"
#guard reads "a = 1979-05-27T00:32:00.999999-07:00\n" == some "{\"a\":\"1979-05-27T00:32:00.999999-07:00\"}"
#guard reads "a = 1979-05-27T00:32:00.1234567891Z\n" == some "{\"a\":\"1979-05-27T00:32:00.123456789Z\"}"
#guard reads "a = 1979-05-27T00:32:00.500Z\n" == some "{\"a\":\"1979-05-27T00:32:00.5Z\"}"
#guard reads "a = 1979-05-27T07:32:00.000000000Z\n" == some "{\"a\":\"1979-05-27T07:32:00Z\"}"
#guard reads "a = 1990-12-31T23:59:60Z\n" == some "{\"a\":\"1990-12-31T23:59:60Z\"}"
#guard reads "a = 1979-05-27T07:32Z\n" == some "{\"a\":\"1979-05-27T07:32:00Z\"}"

-- Local date-times, local dates and local times, year 0, and a date before a comment.
#guard reads "a = 1979-05-27T07:32:00\n" == some "{\"a\":\"1979-05-27T07:32:00\"}"
#guard reads "a = 1979-05-27 07:32:00\n" == some "{\"a\":\"1979-05-27T07:32:00\"}"
#guard reads "a = 1979-05-27T07:32\n" == some "{\"a\":\"1979-05-27T07:32:00\"}"
#guard reads "a = 1979-05-27\n" == some "{\"a\":\"1979-05-27\"}"
#guard reads "a = 0000-01-01\n" == some "{\"a\":\"0000-01-01\"}"
#guard reads "a = 2024-02-29\n" == some "{\"a\":\"2024-02-29\"}"
#guard reads "a = 07:32:00\nb = 07:32\nc = 00:32:00.999999\n" ==
  some "{\"a\":\"07:32:00\",\"b\":\"07:32:00\",\"c\":\"00:32:00.999999\"}"
#guard reads "a = 1979-05-27 # c\n" == some "{\"a\":\"1979-05-27\"}"

-- Invalid dates, times and offsets are refused.
#guard reads "a = 1979-02-30\n" == none
#guard reads "a = 2023-02-29\n" == none
#guard reads "a = 1979-13-01\n" == none
#guard reads "a = 1979-00-01\n" == none
#guard reads "a = 1979-05-00\n" == none
#guard reads "a = 1979-05-27T24:00:00\n" == none
#guard reads "a = 1979-05-27T07:60:00\n" == none
#guard reads "a = 1979-05-27T07:32:61\n" == none
#guard reads "a = 1979-05-27T07:32:00+24:00\n" == none
#guard reads "a = 1979-05-27T07:32:00+07\n" == none
#guard reads "a = 1979-05-27T07:32:00.Z\n" == none
#guard reads "a = 1979-5-27\n" == none
#guard reads "a = 1979-05-27T7:32:00\n" == none
#guard reads "a = 10000-01-01\n" == none

-- Arrays: empty, of mixed types, nested, and across lines with comments and a trailing comma.
#guard reads "a = [1, 2, 3]\nb = []\nc = [ ]\n" == some "{\"a\":[1,2,3],\"b\":[],\"c\":[]}"
#guard reads "a = [1, \"a\", 2.5, true]\n" == some "{\"a\":[1,\"a\",2.5,true]}"
#guard reads "a = [[1, 2], [\"a\"], {b = 1}]\n" == some "{\"a\":[[1,2],[\"a\"],{\"b\":1}]}"
#guard reads "a = [\n  1, # one\n  2,\n]\n" == some "{\"a\":[1,2]}"
#guard reads "a = [ # c\n\n]\n" == some "{\"a\":[]}"
#guard reads "a = [1,]\n" == some "{\"a\":[1]}"
#guard reads "a = [\n1\n,\n2\n]\n" == some "{\"a\":[1,2]}"
#guard reads "a = [1 2]\n" == none
#guard reads "a = [1,,2]\n" == none
#guard reads "a = [,]\n" == none
#guard reads "a = [1, 2\n" == none
#guard reads "a = [1,]]\n" == none

-- Inline tables: empty, nested, with dotted keys, and across lines with comments and a trailing comma (TOML 1.1.0).
#guard reads "a = {x = 1, y = 2}\nb = {}\nc = {a = {b = 1}}\n" ==
  some "{\"a\":{\"x\":1,\"y\":2},\"b\":{},\"c\":{\"a\":{\"b\":1}}}"
#guard reads "a = {a.b = 1, a.c = 2}\n" == some "{\"a\":{\"a\":{\"b\":1,\"c\":2}}}"
#guard reads "a = {x = [1]}\n" == some "{\"a\":{\"x\":[1]}}"
#guard reads "a = {\n  x = 1, # c\n  y = 2,\n}\n" == some "{\"a\":{\"x\":1,\"y\":2}}"
#guard reads "a = { }\n" == some "{\"a\":{}}"
#guard reads "a = {x = 1,,}\n" == none
#guard reads "a = {,}\n" == none
#guard reads "a = {x = 1 y = 2}\n" == none
#guard reads "a = {x = 1\n" == none

-- Inline tables are complete: keys in them are defined once, and nothing extends them.
#guard reads "a = {x = 1, x = 2}\n" == none
#guard reads "a = {x.y = 1, x = 2}\n" == none
#guard reads "a = {x = 1, x.y = 2}\n" == none
#guard reads "a = {x = 1}\na.y = 2\n" == none
#guard reads "a = {}\n[a]\n" == none
#guard reads "a = {x = {}}\n[a.x]\n" == none
#guard reads "a = {}\n[[a]]\n" == none

-- Tables: headers, implicit tables defined later, sub-tables of dotted keys, and white space in headers.
#guard reads "[a]\nx = 1\n[b]\ny = 2\n" == some "{\"a\":{\"x\":1},\"b\":{\"y\":2}}"
#guard reads "x = 1\n[a]\ny = 2\n" == some "{\"a\":{\"y\":2},\"x\":1}"
#guard reads "[a.b.c]\n[a]\nx = 1\n" == some "{\"a\":{\"b\":{\"c\":{}},\"x\":1}}"
#guard reads "[a]\n[a.b]\nc = 1\n" == some "{\"a\":{\"b\":{\"c\":1}}}"
#guard reads "[a]\n[b]\n[a.c]\n" == some "{\"a\":{\"c\":{}},\"b\":{}}"
#guard reads "[a]\nb.c = 1\nb.d = 2\n" == some "{\"a\":{\"b\":{\"c\":1,\"d\":2}}}"
#guard reads "[a]\nb.c = 1\n[a.b.d]\n" == some "{\"a\":{\"b\":{\"c\":1,\"d\":{}}}}"
#guard reads "a.b.c = 1\n[a.b.d]\n" == some "{\"a\":{\"b\":{\"c\":1,\"d\":{}}}}"
#guard reads "[a]\nb.c.d = 1\n[a.b.c.e]\n" == some "{\"a\":{\"b\":{\"c\":{\"d\":1,\"e\":{}}}}}"
#guard reads "[a.b]\nx = 1\na.b.y = 2\n" == some "{\"a\":{\"b\":{\"a\":{\"b\":{\"y\":2}},\"x\":1}}}"
#guard reads "[ a . b ]\n[ \"a b\" ]\n" == some "{\"a\":{\"b\":{}},\"a b\":{}}"
#guard reads "[a] # c\n" == some "{\"a\":{}}"

-- Tables refused: defined twice, by a header or by dotted keys; a header naming a value; a dotted key extending a table
-- that a header made for a table under it; and malformed headers.
#guard reads "[a]\n[a]\n" == none
#guard reads "[a.b]\n[a]\n[a]\n" == none
#guard reads "[a.b]\n[a.b.c]\n[a.b]\n" == none
#guard reads "a.b = 1\n[a]\n" == none
#guard reads "a.b.c = 1\n[a.b]\n" == none
#guard reads "[a]\nb.c = 1\n[a.b]\n" == none
#guard reads "[a]\nb = 1\n[a.b]\n" == none
#guard reads "[a]\nb = {}\n[a.b]\n" == none
#guard reads "[a.b.c]\n[a]\nb.d = 1\n" == none
#guard reads "[a.b]\nc = 1\n[a]\nb.d = 1\n" == none
#guard reads "[]\n" == none
#guard reads "[a\n" == none
#guard reads "[a] b = 1\n" == none
#guard reads "[a.]\n" == none

-- Arrays of tables: elements, their sub-tables and arrays, which name the newest element.
#guard reads "[[a]]\nx = 1\n[[a]]\nx = 2\n" == some "{\"a\":[{\"x\":1},{\"x\":2}]}"
#guard reads ("[[fruit]]\nname = \"apple\"\n[fruit.physical]\ncolor = \"red\"\n" ++
    "[[fruit.variety]]\nname = \"red delicious\"\n[[fruit]]\nname = \"banana\"\n") ==
  some ("{\"fruit\":[{\"name\":\"apple\",\"physical\":{\"color\":\"red\"}," ++
    "\"variety\":[{\"name\":\"red delicious\"}]},{\"name\":\"banana\"}]}")
#guard reads "[[a]]\n[a.b]\nx = 1\n[[a]]\n[a.b]\nx = 2\n" == some "{\"a\":[{\"b\":{\"x\":1}},{\"b\":{\"x\":2}}]}"
#guard reads "[[a.b]]\n[a]\nc = 1\n" == some "{\"a\":{\"b\":[{}],\"c\":1}}"
#guard reads "[[a]]\nb.c = 1\n[[a]]\nb.c = 2\n" == some "{\"a\":[{\"b\":{\"c\":1}},{\"b\":{\"c\":2}}]}"
#guard reads "[[ a ]]\n" == some "{\"a\":[{}]}"

-- Arrays of tables refused: appending to an array, a table or an inline table, a header naming an array of tables, and
-- malformed headers.
#guard reads "a = [1]\n[[a]]\n" == none
#guard reads "a = []\n[[a]]\n" == none
#guard reads "[a]\n[[a]]\n" == none
#guard reads "[a.b]\n[[a]]\n" == none
#guard reads "[[a]]\n[a]\n" == none
#guard reads "[[a]\n" == none
#guard reads "[ [a]]\n" == none
#guard reads "[[a] ]\n" == none

-- Why a text is refused, at the byte it concerns: an expected value, `=`, `]`, `]]`, `,` or a newline.
#guard why "a =\n".toUTF8 == some "at byte 3: expected a value"
#guard why "= 1\n".toUTF8 == some "at byte 0: expected a key"
#guard why "a 1\n".toUTF8 == some "at byte 2: expected `=` after the key"
#guard why "[a\n".toUTF8 == some "at byte 2: expected `]` after the header's key"
#guard why "[[a]\n".toUTF8 == some "at byte 3: expected `]]` after the header's key"
#guard why "a = [1 2]\n".toUTF8 == some "at byte 7: expected `,` or `]` after the array's value"
#guard why "a = {x = 1 y = 2}\n".toUTF8 ==
  some "at byte 11: expected `,` or `}` after the inline table's key/value pair"
#guard why "a = 1 b = 2\n".toUTF8 == some "at byte 6: expected a newline or the end of the text"
#guard why "a = \"x\x01y\"\n".toUTF8 == some "at byte 4: expected a value"
#guard why "# \x01\n".toUTF8 == some "at byte 0: expected a key"

-- Why a text is refused: inf and nan, a key or table defined twice, a dotted key into a table it does not define, and
-- appending to what is not an array of tables.
#guard why "a = nan\n".toUTF8 == some "at byte 4: inf and nan have no exact decimal value"
#guard why "x = 1\na = -inf\n".toUTF8 == some "at byte 10: inf and nan have no exact decimal value"
#guard why "a = 1\na = 2\n".toUTF8 == some "at byte 6: the key is defined twice"
#guard why "[a]\n[a]\n".toUTF8 == some "at byte 5: the table is defined twice"
#guard why "a.b = 1\n[a]\n".toUTF8 == some "at byte 9: the table is defined twice"
#guard why "[a.b.c]\n[a]\nb.d = 1\n".toUTF8 == some "at byte 12: the dotted key extends a table that it does not define"
#guard why "a = 1\na.b = 2\n".toUTF8 == some "at byte 6: the dotted key extends a value"
#guard why "a = {x = 1}\na.y = 2\n".toUTF8 == some "at byte 12: the dotted key extends an inline table"
#guard why "a = [1]\n[[a]]\n".toUTF8 == some "at byte 10: the header appends to an array, not to an array of tables"
#guard why "[a]\n[[a]]\n".toUTF8 ==
  some "at byte 6: the header appends to a table that a header defined, not to an array of tables"
#guard why "[[a]]\n[a]\n".toUTF8 == some "at byte 7: the header names an array of tables"
#guard why "\uFEFFa = 1\n".toUTF8 == some "at byte 0: the text starts with a byte order mark"

-- Bytes that are not UTF-8 are refused at the first byte that is not.
#guard why ⟨#[97, 32, 61, 32, 0xFF, 10]⟩ == some "at byte 4: not UTF-8"
#guard why ⟨#[97, 32, 61, 32, 34, 0xE2, 0x82, 34, 10]⟩ == some "at byte 7: not UTF-8"
#guard why ⟨#[97, 32, 61, 32, 34, 0xED, 0xA0, 0x80, 34, 10]⟩ == some "at byte 6: not UTF-8"

-- Depth: the root table is 1 deep, and each array, inline table, table of a dotted key or a header, and array of
-- tables is 1 deeper than what holds it. Each form at the bound is read, and one past it is refused where it goes past.
#guard readsWithin 1 "a = 1\n" == some "{\"a\":1}"
#guard readsWithin 0 "a = 1\n" == none
#guard readsWithin 0 "" == none
#guard readsWithin 3 "a = [[1]]\n" == some "{\"a\":[[1]]}"
#guard whyWithin 2 "a = [[1]]\n".toUTF8 == some "at byte 5: nesting deeper than 2"
#guard readsWithin 3 "a = {b = {}}\n" == some "{\"a\":{\"b\":{}}}"
#guard whyWithin 2 "a = {b = {}}\n".toUTF8 == some "at byte 9: nesting deeper than 2"
#guard readsWithin 3 "a.b.c = 1\n" == some "{\"a\":{\"b\":{\"c\":1}}}"
#guard whyWithin 2 "a.b.c = 1\n".toUTF8 == some "at byte 4: nesting deeper than 2"
#guard readsWithin 3 "[a.b]\n" == some "{\"a\":{\"b\":{}}}"
#guard whyWithin 2 "[a.b]\n".toUTF8 == some "at byte 3: nesting deeper than 2"
#guard readsWithin 3 "[[a]]\n" == some "{\"a\":[{}]}"
#guard whyWithin 2 "[[a]]\n".toUTF8 == some "at byte 2: nesting deeper than 2"
#guard readsWithin 4 "[a]\nb.c = [1]\n" == some "{\"a\":{\"b\":{\"c\":[1]}}}"
#guard whyWithin 3 "[a]\nb.c = [1]\n".toUTF8 == some "at byte 10: nesting deeper than 3"
#guard readsWithin 5 "[[a]]\n[[a.b]]\n" == some "{\"a\":[{\"b\":[{}]}]}"
#guard whyWithin 4 "[[a]]\n[[a.b]]\n".toUTF8 == some "at byte 8: nesting deeper than 4"

/-! ### The writer -/

/-- The table of the members `ms`, their keys increasing, that the writer writes the text of, read back, as a JSON
text, and the table as a JSON text. -/
private def roundTrip (ms : List (String × Value)) : Option String × String :=
  let t := Members.ofSorted none ms
  ((read 100 (TOML.write t).toUTF8).toOption.map Value.render, (Value.table t).render)

/-- Strings of every escape class: quotation marks and backslashes; the control characters, each escaped but tab;
U+007F; and characters past ASCII, which are not escaped. Keys too are basic strings. -/
private def strings : List (String × Value) := [
  ("", .string ""),
  ("\u0001 key", .string "\u0000\u0001\u0008\n\u000b\u000c\r\u001b\u001f"),
  ("a b", .string "tab\there"),
  ("a.b", .string "\"quoted\" and \\back\\slashed\\"),
  ("del", .string "\u007f"),
  ("plain", .string " !#$%&'()*+,-./09:;<=>?@AZ[]^_`az{|}~"),
  ("unicode", .string "é\u0080 😀\uFEFF\u2028")]

/-- Decimals with negative and positive exponents, zero, and integers of any size. -/
private def numbers : List (String × Value) := [
  ("big", .integer (2 ^ 100)),
  ("d1", .decimal (Decimal.normalize 15 (-3))),
  ("d2", .decimal (Decimal.normalize 0 5)),
  ("d3", .decimal (Decimal.normalize (-1200) 0)),
  ("d4", .decimal (Decimal.normalize (-12) 7)),
  ("d5", .decimal (Decimal.normalize 1 (-1000))),
  ("d6", .decimal (Decimal.normalize (-123456789) (-20))),
  ("n1", .integer 0),
  ("n2", .integer (-42)),
  ("n3", .integer (-(2 ^ 100)))]

/-- Arrays and tables, empty and nested, and booleans. -/
private def nested : List (String × Value) := [
  ("a", .array #[]),
  ("b", .array #[.boolean true, .boolean false, .array #[.integer 1, .string "x"], .tableOf [("k", .integer 2)]]),
  ("t", .table .nil),
  ("u", .tableOf [("v", .tableOf [("w", .array #[.table .nil, .tableOf [("x", .boolean true)]])])])]

-- What the writer writes: a line for each member, its key a basic string.
#guard TOML.write (.ofSorted none [("a", .integer 1), ("b", .integer (-42))]) == "\"a\" = 1\n\"b\" = -42\n"
#guard TOML.write (.ofSorted none [("d", .decimal (Decimal.normalize 0 0)),
    ("e", .decimal (Decimal.normalize (-15) (-3)))]) == "\"d\" = 0.0\n\"e\" = -15e-3\n"
#guard TOML.write (.ofSorted none [("s", .string "\"\\\u0001\n\u007f\té")]) ==
  "\"s\" = \"\\\"\\\\\\u0001\\u000a\\u007f\té\"\n"
#guard TOML.write (.ofSorted none [("t", .tableOf [("x", .array #[.boolean true, .boolean false])])]) ==
  "\"t\" = {\"x\" = [true, false]}\n"
#guard TOML.write .nil == ""

-- Written tables read back as themselves.
#guard let (a, b) := roundTrip strings; a == some b
#guard let (a, b) := roundTrip numbers; a == some b
#guard let (a, b) := roundTrip nested; a == some b
#guard let (a, b) := roundTrip []; a == some b

/-! ### Typed decoding -/

/-- What a TOML text decodes to as a point, as the JSON text of the point, or the error. -/
def point (s : String) : String :=
  match read 100 s.toUTF8 with
  | .error e => e.text
  | .ok v =>
    match (fromValue? v : Except String Example.Point) with
    | .ok p => (toValue p).render
    | .error message => message

-- A derived type decodes from TOML as `fromValue?` decodes it from the value JSON holds.
#guard point "# a point\nx = 1\ny = -2\nlabel = \"origin\"\n" == "{\"label\":\"origin\",\"x\":1,\"y\":-2}"
#guard point "x = 1\ny = -2\n" == "{\"x\":1,\"y\":-2}"
#guard point "x = 1\ny = [2]\n" == "y: expected an integer, found array [2]"
#guard point "x = 1\ny = 2\nx = 3\n" == "at byte 12: the key is defined twice"

/-! ### Large inputs -/

/-- Fails with the message unless the condition holds. -/
def expect (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)

/-- The JSON text of the table that the TOML text holds, read within depth 1000, or an error. -/
def readText (s : String) : IO String :=
  match read 1000 s.toUTF8 with
  | .ok v => pure v.render
  | .error e => throw (IO.userError e.text)

/-- Tables of 10⁵ key/value pairs, an array of 10⁵ tables, and 10⁵ dotted keys under one table are read. -/
@[tests] def largeTables : IO Unit := do
  let n := 100000
  let sorted := ((List.range n).map fun i => (s!"k{i}", i)).mergeSort fun a b => decide (a.1 ≤ b.1)
  let members := "{" ++ ",".intercalate (sorted.map fun (k, i) => s!"\"{k}\":{i}") ++ "}"
  expect ((← readText (String.join ((List.range n).map fun i => s!"k{i} = {i}\n"))) == members) "the key/value pairs"
  expect ((← readText (copies n "[[a]]\n")) == "{\"a\":[" ++ ",".intercalate (List.replicate n "{}") ++ "]}")
    "the array of tables"
  expect ((← readText ("[t]\n" ++ String.join ((List.range n).map fun i => s!"a.k{i} = {i}\n"))) ==
    "{\"t\":{\"a\":" ++ members ++ "}}") "the dotted keys"
  expect ((← readText ("a = {" ++ ", ".intercalate ((List.range n).map fun i => s!"k{i} = {i}") ++ "}\n")) ==
    "{\"a\":" ++ members ++ "}") "the inline table"

/-- Strings of 10⁶ characters, of each kind, and integers of 10⁵ digits, in bases 2, 8, 10 and 16, are read. -/
@[tests] def largeScalars : IO Unit := do
  let a := copies 1000000 "a"
  let table := "{\"s\":\"" ++ a ++ "\"}"
  expect ((← readText ("s = \"" ++ a ++ "\"\n")) == table) "the basic string"
  expect ((← readText ("s = '" ++ a ++ "'\n")) == table) "the literal string"
  expect ((← readText ("s = \"\"\"" ++ a ++ "\"\"\"\n")) == table) "the multi-line basic string"
  expect ((← readText ("s = '''" ++ a ++ "'''\n")) == table) "the multi-line literal string"
  expect ((← readText ("s = \"" ++ copies 200000 "\\u00e9\\x41" ++ "\"\n")) ==
    "{\"s\":\"" ++ copies 200000 "éA" ++ "\"}") "the escapes"
  expect ((← readText ("s = '''\n" ++ copies 100000 "line\r\n" ++ "'''\n")) ==
    "{\"s\":\"" ++ copies 100000 "line\\n" ++ "\"}") "the lines"
  let integer (n : Int) := "{\"n\":" ++ (Value.integer n).render ++ "}"
  expect ((← readText ("n = 0b" ++ copies 100000 "1" ++ "\n")) == integer (2 ^ 100000 - 1)) "the binary integer"
  expect ((← readText ("n = 0o" ++ copies 100000 "7" ++ "\n")) == integer (8 ^ 100000 - 1)) "the octal integer"
  expect ((← readText ("n = -" ++ copies 100000 "9" ++ "\n")) == "{\"n\":-" ++ copies 100000 "9" ++ "}")
    "the decimal integer"
  expect ((← readText ("n = 0x" ++ copies 100000 "f" ++ "\n")) == integer (16 ^ 100000 - 1)) "the hexadecimal integer"

/-- Nesting exactly 1000 deep is read, and 1001 deep refused, in arrays, inline tables, dotted keys, and headers of
tables and of arrays of tables; and 10⁶ brackets, and keys of 10⁵ names, are refused without exhausting the stack. -/
@[tests] def deepNesting : IO Unit := do
  let array (k : Nat) := "a = " ++ copies (k - 1) "[" ++ copies (k - 1) "]" ++ "\n"
  let inline (k : Nat) := "a = " ++ copies (k - 2) "{b = " ++ "{}" ++ copies (k - 2) "}" ++ "\n"
  let dotted (k : Nat) := ".".intercalate (List.replicate k "a") ++ " = 1\n"
  let header (k : Nat) := "[" ++ ".".intercalate (List.replicate (k - 1) "a") ++ "]\n"
  let arrayHeader (k : Nat) := "[[" ++ ".".intercalate (List.replicate (k - 2) "a") ++ "]]\n"
  let deeper (s : String) : Bool := ((why s.toUTF8).map (·.endsWith ": nesting deeper than 1000")) == some true
  for (name, text) in [("array", array), ("inline table", inline), ("dotted key", dotted), ("header", header),
      ("array header", arrayHeader)] do
    expect (((read 1000 (text 1000).toUTF8).toOption.map Value.depth) == some 1000) s!"the {name} 1000 deep"
    expect (deeper (text 1001)) s!"the {name} 1001 deep"
  expect (deeper ("a = " ++ copies 1000000 "[")) "the brackets"
  expect (deeper ("a = " ++ copies 1000000 "{b = ")) "the inline tables"
  expect (deeper (".".intercalate (List.replicate 100000 "a") ++ " = 1\n")) "the dotted key"
  expect (deeper ("[" ++ ".".intercalate (List.replicate 100000 "a") ++ "]\n")) "the header"

/-- A TOML text of more than a megabyte is read as ExactJSON reads the JSON text of the same table. -/
@[tests] def largeDocument : IO Unit := do
  let n := 16000
  let toml := String.join ((List.range n).map fun i =>
    s!"[[items]]\nid = {i}\nname = \"n{i}\"\ntags = [\"a\", \"b\"]\nv = {i}.5e-3\nok = {i % 2 == 0}\n" ++
      s!"at = 1979-05-27T07:32:00Z\npoint = \{x = {i}, y = -{i}}\n")
  let json := "{\"items\": [\n" ++ ",\n".intercalate ((List.range n).map fun i =>
    s!"  \{\"at\": \"1979-05-27T07:32:00Z\", \"id\": {i}, \"name\": \"n{i}\", \"ok\": {i % 2 == 0}, " ++
      s!"\"point\": \{\"x\": {i}, \"y\": -{i}}, \"tags\": [\"a\", \"b\"], \"v\": {i}.5e-3}") ++ "\n]}\n"
  expect (toml.toUTF8.size > 1000000) "the text has more than a megabyte"
  match (Value.reader 1000).run json.toUTF8, read 1000 toml.toUTF8 with
  | .ok v, .ok w => expect (v.render == w.render) "the TOML text is read as ExactJSON reads the JSON text"
  | _, _ => throw (IO.userError "a text is refused")

def main := SoftwareChallenge.testsMain
