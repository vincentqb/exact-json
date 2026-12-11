module

import ExactJSON
import Solution.ExactJSON.FramingLaws
import Solution.ExactJSON.TypedLaws
meta import ExactJSON

open ExactJSON

-- So that the tests compare results whole: core's Except derives no DecidableEq.
deriving instance DecidableEq for Except

/-- What a framed reader of values yields for a part. -/
abbrev Result := Except (FrameError ReadError) Value

/-- What a framed reader yields for a part whose text is `s`: `s` read alone. -/
def alone (s : String) : Result := ((Value.reader 100).run s.toUTF8).mapError .refused

/-- A part refused at `offset`, as `message` says. -/
def refused (offset : Nat) (message : String) : Result := .error (.refused ⟨offset, message⟩)

/-- What a framed reader yields on bytes that arrive in the given chunks: the results of its feeds, and of its
finish. -/
def streamWith (reader : FramedReader.{0} (FrameError ReadError) Value) (chunks : List ByteArray) :
    List Result × Option Result :=
  let fed := chunks.foldl (fun (acc : reader.State × Array Result) c =>
      let r := reader.feed acc.1 c
      (r.1, acc.2 ++ r.2)) (reader.start, #[])
  (fed.2.toList, reader.finish fed.1)

def streamBytes (chunks : List ByteArray) : List Result × Option Result := streamWith (Value.reader 100).lines chunks

def streamSeq (chunks : List ByteArray) : List Result × Option Result := streamWith (Value.reader 100).seq chunks

def cutAt (b : ByteArray) : List Nat → List ByteArray
  | [] => [b]
  | n :: ns => b.extract 0 n :: cutAt (b.extract n b.size) ns

def session : String :=
  "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\"}}\n" ++
  "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}\n" ++
  "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":tools/list}\n" ++
  "\n" ++
  "{\"jsonrpc\": \"2.0\", \"id\": 3, \"method\": \"tools/call\", \"params\": {\"arguments\": {\"text\": \"héllo\"}}}\n"

def sessionLines : List String := (session.splitOn "\n").dropLast

#guard sessionLines.length == 5

#guard (streamBytes [session.toUTF8]).1 == sessionLines.map alone

#guard (streamBytes [session.toUTF8]).1.map (·.map Value.render) ==
  [.ok "{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\"}}",
    .ok "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}",
    .error (.refused ⟨34, "no JSON text within the depth limit goes on with this character"⟩),
    .error (.refused ⟨0, "the text ends early"⟩),
    .ok "{\"id\":3,\"jsonrpc\":\"2.0\",\"method\":\"tools/call\",\"params\":{\"arguments\":{\"text\":\"héllo\"}}}"]

#guard (streamBytes [session.toUTF8]).2 == none

#guard (streamBytes (cutAt session.toUTF8 [1, 1, 38, 1, 49, 1, 59, 1, 1, 78, 6, 1])) ==
  streamBytes [session.toUTF8]

def small : ByteArray := "1\n[2,\"é\"]\n{}x\n\n".toUTF8

#guard (List.range (small.size + 1)).all fun i =>
  (List.range (small.size + 1 - i)).all fun j =>
    streamBytes (cutAt small [i, j]) == streamBytes [small]

#guard streamBytes [small] == ([alone "1", alone "[2,\"é\"]",
  refused 2 "no JSON text within the depth limit goes on with this character", refused 0 "the text ends early"], none)

-- The bytes after the last line feed may have been cut short, so they read as unended, whole text or not.
#guard streamBytes ["{\"a\":1}\n{\"b\":".toUTF8] == ([alone "{\"a\":1}"], some (.error .unended))

#guard streamBytes ["{\"a\":1}\n{\"b\":2}".toUTF8] == ([alone "{\"a\":1}"], some (.error .unended))

-- A line is canonical when the canonical text of its value is the line: the second one here is not.
#guard (streamBytes ["{\"a\":1}\n{\"a\": 1}\n".toUTF8]).1.map (·.toOption.map Value.render) ==
  [some "{\"a\":1}", some "{\"a\":1}"]

-- The run of the line reader and the stream give each text one result per line, as readEachLine does.
#guard [session, "", "1", "1\n2", "\n\n", "[\n1]\n"].all fun t =>
  let (outs, fin) := streamBytes [t.toUTF8]
  ((Value.reader 100).lines.run t.toUTF8).toList == outs ++ fin.toList &&
    (readEachLine (Value.reader 100).run t.toUTF8).toList == outs ++ fin.toList

/-- The reader of natural numbers, bound at depth 10. -/
def natReader : ByteReader.{0} DecodeError Nat := (Value.reader 10).decode

def decodedNats (b : ByteArray) : List (Except (FrameError DecodeError) Nat) :=
  let reader := natReader.lines
  (reader.feed reader.start b).2.toList

#guard (decodedNats "1\n2\n\"x\"\n7\n".toUTF8).map (·.toOption) == [some 1, some 2, none, some 7]

#guard decodedNats "1\n2\n\"x\"\n7\n".toUTF8 ==
  ["1", "2", "\"x\"", "7"].map fun l => (natReader.run l.toUTF8).mapError .refused

#guard natReader.lines.run "1\n\"x\"\n7".toUTF8 ==
  #[.ok 1, (natReader.run "\"x\"".toUTF8).mapError .refused, .error .unended]

-- A JSON text sequence: an element after each record separator, which may span lines, read without the line feed
-- that ends it. A separator that no line feed follows before the next one, or the end, starts an element that may
-- have been cut short, as one cut before its first byte.
def seqSession : String :=
  "\x1e{\"b\":1,\"a\":[1, 2]}\n" ++
  "\x1e[1,\n2]\n" ++
  "\x1e\x1e\"é\"\n" ++
  "\x1e1 2\n" ++
  "\x1e{\"x\":\n" ++
  "\x1e3\n\x1e"

#guard streamSeq [seqSession.toUTF8] ==
  ([alone "{\"b\":1,\"a\":[1, 2]}", alone "[1,\n2]", .error .unended, alone "\"é\"",
    refused 2 "no JSON text within the depth limit goes on with this character", refused 5 "the text ends early",
    alone "3"], some (.error .unended))

#guard (List.range (seqSession.utf8ByteSize + 1)).all fun i =>
  streamSeq (cutAt seqSession.toUTF8 [i]) == streamSeq [seqSession.toUTF8]

def smallSeq : ByteArray := "x\x1e1\n\x1e[2,\n\"é\"]\n\x1e\x1e{}\n\n\x1e3".toUTF8

#guard (List.range (smallSeq.size + 1)).all fun i =>
  (List.range (smallSeq.size + 1 - i)).all fun j =>
    streamSeq (cutAt smallSeq [i, j]) == streamSeq [smallSeq]

#guard streamSeq [smallSeq] ==
  ([.error .unstarted, alone "1", alone "[2,\n\"é\"]", .error .unended, alone "{}\n"], some (.error .unended))

-- Separators in a row: the first starts an element that no line feed ends.
#guard (Value.reader 100).seq.run "\x1e\x1e1\n".toUTF8 == #[.error .unended, .ok (.integer 1)]

#guard streamSeq ["\x1e\x1e1\n".toUTF8] == ([.error .unended], some (.ok (.integer 1)))

#guard streamSeq ["\x1e\x1e".toUTF8] == ([.error .unended], some (.error .unended))

-- A separator at the end starts an element with no bytes, which may have been cut short.
#guard (Value.reader 100).seq.run "\x1e1\n\x1e".toUTF8 == #[.ok (.integer 1), .error .unended]

#guard streamSeq ["\x1e1\n\x1e".toUTF8] == ([.ok (.integer 1)], some (.error .unended))

-- An element's text may hold line feeds; only the one that ends the element is left out.
#guard (Value.reader 100).seq.run "\x1e[1,\n2]\n\x1e\n\n3\n\n\n".toUTF8 == #[alone "[1,\n2]", alone "\n\n3\n\n"]

#guard ((Value.reader 100).seq.run "\x1e[1,\n2]\n\x1e\n\n3\n\n\n".toUTF8).map (·.map Value.render) ==
  #[.ok "[1,2]", .ok "3"]

#guard (Value.reader 100).seq.run "\x1e[\n\n".toUTF8 == #[refused 2 "the text ends early"]

-- The reader reads an element's text, as it reads a line's, so an element is canonical, as a line is, when the
-- canonical text of its value is the element's text: only the first one here is.
#guard ((Value.reader 100).seq.run "\x1e{\"a\":1}\n\x1e{\"a\": 1}\n\x1e1\n\n".toUTF8).map
    (·.toOption.map Value.render) ==
  #[some "{\"a\":1}", some "{\"a\":1}", some "1"]

#guard streamSeq ["\x1e1\n\x1e2".toUTF8] == ([.ok (.integer 1)], some (.error .unended))

#guard streamSeq ["1\n".toUTF8] == ([], some (.error .unstarted))

#guard streamSeq ["".toUTF8] == ([], none)

-- The run of the sequence reader and the stream give each text one result per element, as readEachElement does.
#guard [seqSession, "", "1", "\x1e", "\x1e1", "\x1e1\n", "1\x1e2\n\x1e", "\x1e\n", "\x1e \n\x1e\"a\nb\"\n",
    "\x1e\x1e1\n", "\x1e1\n\n", "\x1e\n\n"].all fun t =>
  let (outs, fin) := streamSeq [t.toUTF8]
  ((Value.reader 100).seq.run t.toUTF8).toList == outs ++ fin.toList &&
    (readEachElement (Value.reader 100).run t.toUTF8).toList == outs ++ fin.toList

/-- The canonical text of a JSON text sequence of the values `vs`: each one's after a record separator, and a line
feed. -/
def seqOf (vs : List Value) : String := String.join (vs.map fun v => "\x1e" ++ v.render ++ "\n")

#guard seqOf [.null, .array #[.integer 1], .string "\x1e"] == "\x1enull\n\x1e[1]\n\x1e\"\\u001e\"\n"

#guard (Value.reader 100).seq.run (seqOf [.null, .array #[.integer 1], .string "\x1e"]).toUTF8 ==
  #[.ok .null, .ok (.array #[.integer 1]), .ok (.string "\x1e")]

#guard natReader.seq.run (seqOf ([1, 2, 3].map toValue)).toUTF8 == #[.ok 1, .ok 2, .ok 3]

#guard natReader.seq.run "\x1e1\n\x1e\"x\"\n\x1e\x1e7".toUTF8 ==
  #[.ok 1, (natReader.run "\"x\"".toUTF8).mapError .refused, .error .unended, .error .unended]

example (l : (Value.reader 10).lines.State) (b : ByteArray) := (Value.reader 10).lines.feed_eq l b

example (l : (Value.reader 10).seq.State) (b : ByteArray) := (Value.reader 10).seq.feed_eq l b

example (b : ByteArray) := lines_stream (Value.reader 10) b

example (b : ByteArray) := seq_stream (Value.reader 10) b

example (b : ByteArray) := ByteReader.decode_run (α := Nat) (Value.reader 10) b

instance : FromValue (ULift.{1} Nat) where
  fromValue? v :=
    match (fromValue? v : Except String Nat) with
    | .ok n => .ok ⟨n⟩
    | .error e => .error e

structure Box1 (α : Type 1) where
  x : α

derive_json FromValue for Box1

def decodedBoxes (b : ByteArray) : List (Option Nat) :=
  let reader := ((Value.reader 10).decode (α := Box1 (ULift.{1} Nat))).lines
  (reader.feed reader.start b).2.toList.map fun r => r.toOption.map (·.x.down)

#guard decodedBoxes "{\"x\":1}\n{\"x\":\"y\"}\n{\"note\":0,\"x\":12}\n".toUTF8 == [some 1, none, some 12]

example (b : ByteArray) := ByteReader.decode_run (α := Box1 (ULift.{1} Nat)) (Value.reader 10) b
