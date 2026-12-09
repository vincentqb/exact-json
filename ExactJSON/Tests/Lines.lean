module

import ExactJSON
import ExactJSON.FramingLaws
meta import ExactJSON

open ExactJSON

def shownResult : Except (FrameError ReadError) Value → String
  | .ok v => v.render
  | .error (.refused e) => s!"error at {e.offset}: {e.message}"
  | .error .unended => "unended"
  | .error .unstarted => "unstarted"

/-- What a framed reader yields on bytes that arrive in the given chunks: the results of its feeds, and of its
finish. -/
def streamWith (reader : FramedReader.{0} (FrameError ReadError) Value) (chunks : List ByteArray) :
    List String × Option String :=
  let fed := chunks.foldl (fun (acc : reader.State × Array (Except (FrameError ReadError) Value)) c =>
      let r := reader.feed acc.1 c
      (r.1, acc.2 ++ r.2)) (reader.start, #[])
  (fed.2.toList.map shownResult, (reader.finish fed.1).map shownResult)

def streamBytes (chunks : List ByteArray) : List String × Option String := streamWith (Value.reader 100).lines chunks

def streamSeq (chunks : List ByteArray) : List String × Option String := streamWith (Value.reader 100).seq chunks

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

#guard (streamBytes [session.toUTF8]).1 ==
  sessionLines.map fun l => shownResult ((Value.read 100 l.toUTF8).mapError .refused)

#guard (streamBytes [session.toUTF8]).1 ==
  ["{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\"}}",
    "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}",
    "error at 34: no JSON text within the depth limit goes on with this character",
    "error at 0: the text ends early",
    "{\"id\":3,\"jsonrpc\":\"2.0\",\"method\":\"tools/call\",\"params\":{\"arguments\":{\"text\":\"héllo\"}}}"]

#guard (streamBytes [session.toUTF8]).2 == none

#guard (streamBytes (cutAt session.toUTF8 [1, 1, 38, 1, 49, 1, 59, 1, 1, 78, 6, 1])) ==
  streamBytes [session.toUTF8]

def small : ByteArray := "1\n[2,\"é\"]\n{}x\n\n".toUTF8

#guard (List.range (small.size + 1)).all fun i =>
  (List.range (small.size + 1 - i)).all fun j =>
    streamBytes (cutAt small [i, j]) == streamBytes [small]

#guard streamBytes [small] == (["1", "[2,\"é\"]", "error at 2: no JSON text within the depth limit goes on with this character",
  "error at 0: the text ends early"], none)

-- The bytes after the last line feed may have been cut short, so they read as unended, whole text or not.
#guard streamBytes ["{\"a\":1}\n{\"b\":".toUTF8] == (["{\"a\":1}"], some "unended")

#guard streamBytes ["{\"a\":1}\n{\"b\":2}".toUTF8] == (["{\"a\":1}"], some "unended")

#guard (readEachLine (Value.readCanonical 100) "{\"a\":1}\n{\"a\": 1}\n".toUTF8).map shownResult ==
  #["{\"a\":1}", "error at 5: not canonical: the canonical text has '1' here"]

-- Value.readLines and the stream give each text one result per line, as readEachLine does.
#guard [session, "", "1", "1\n2", "\n\n", "[\n1]\n"].all fun t =>
  let (outs, fin) := streamBytes [t.toUTF8]
  (Value.readLines 100 t.toUTF8).toList.map shownResult == outs ++ fin.toList &&
    (readEachLine (Value.read 100) t.toUTF8).toList.map shownResult == outs ++ fin.toList

def decodedNats (b : ByteArray) : List (Except (FrameError DecodeError) Nat) :=
  let reader := (decoder (α := Nat) 10).lines
  (reader.feed reader.start b).2.toList

#guard (decodedNats "1\n2\n\"x\"\n7\n".toUTF8).map (·.toOption) == [some 1, some 2, none, some 7]

#guard (decodedNats "1\n2\n\"x\"\n7\n".toUTF8).map (·.toOption) ==
  ["1", "2", "\"x\"", "7"].map fun l => (decode (α := Nat) 10 l.toUTF8).toOption

#guard (decodeLines (α := Nat) 10 "1\n\"x\"\n7".toUTF8).toList.map (·.toOption) == [some 1, none, none]

-- A JSON text sequence: an element after each record separator, which may span lines; separators in a row make no
-- element, and neither does a separator at the end.
def seqSession : String :=
  "\x1e{\"b\":1,\"a\":[1, 2]}\n" ++
  "\x1e[1,\n2]\n" ++
  "\x1e\x1e\"é\"\n" ++
  "\x1e1 2\n" ++
  "\x1e{\"x\":\n" ++
  "\x1e3\n\x1e"

#guard streamSeq [seqSession.toUTF8] ==
  (["{\"a\":[1,2],\"b\":1}", "[1,2]", "\"é\"",
    "error at 2: no JSON text within the depth limit goes on with this character",
    "error at 6: the text ends early", "3"], none)

#guard (List.range (seqSession.utf8ByteSize + 1)).all fun i =>
  streamSeq (cutAt seqSession.toUTF8 [i]) == streamSeq [seqSession.toUTF8]

def smallSeq : ByteArray := "x\x1e1\n\x1e[2,\n\"é\"]\n\x1e\x1e{}\n\x1e3".toUTF8

#guard (List.range (smallSeq.size + 1)).all fun i =>
  (List.range (smallSeq.size + 1 - i)).all fun j =>
    streamSeq (cutAt smallSeq [i, j]) == streamSeq [smallSeq]

#guard streamSeq [smallSeq] == (["unstarted", "1", "[2,\"é\"]", "{}"], some "unended")

#guard streamSeq ["\x1e1\n\x1e2".toUTF8] == (["1"], some "unended")

#guard streamSeq ["1\n".toUTF8] == ([], some "unstarted")

#guard streamSeq ["".toUTF8] == ([], none)

#guard streamSeq ["\x1e\x1e".toUTF8] == ([], none)

-- Value.readSeq and the stream give each text one result per element, as readEachElement does.
#guard [seqSession, "", "1", "\x1e", "\x1e1", "\x1e1\n", "1\x1e2\n\x1e", "\x1e\n", "\x1e \n\x1e\"a\nb\"\n"].all fun t =>
  let (outs, fin) := streamSeq [t.toUTF8]
  (Value.readSeq 100 t.toUTF8).toList.map shownResult == outs ++ fin.toList &&
    (readEachElement (Value.read 100) t.toUTF8).toList.map shownResult == outs ++ fin.toList

#guard Value.renderSeq #[.null, .array #[.integer 1], .string "\x1e"] == "\x1enull\n\x1e[1]\n\x1e\"\\u001e\"\n"

#guard (Value.readSeq 100 (Value.renderSeq #[.null, .array #[.integer 1], .string "\x1e"]).toUTF8).toList.map
  shownResult == ["null", "[1]", "\"\\u001e\""]

#guard (decodeSeq (α := Nat) 10 (encodeSeq #[1, 2, 3]).toUTF8).toList.map (·.toOption) == [some 1, some 2, some 3]

#guard (decodeSeq (α := Nat) 10 "\x1e1\n\x1e\"x\"\n\x1e7".toUTF8).toList.map (·.toOption) == [some 1, none, none]

example (l : (Value.reader 10).lines.State) (b : ByteArray) := (Value.reader 10).lines.feed_eq l b

example (l : (Value.reader 10).seq.State) (b : ByteArray) := (Value.reader 10).seq.feed_eq l b

example (b : ByteArray) := lines_stream (Value.reader 10) b

example (b : ByteArray) := seq_stream (Value.reader 10) b

example (b : ByteArray) := decode_stream (α := Nat) 10 b

instance : FromValue (ULift.{1} Nat) where
  fromValue? v :=
    match (fromValue? v : Except String Nat) with
    | .ok n => .ok ⟨n⟩
    | .error e => .error e

structure Box1 (α : Type 1) where
  x : α

derive_json FromValue for Box1

def decodedBoxes (b : ByteArray) : List (Option Nat) :=
  let reader := (decoder (α := Box1 (ULift.{1} Nat)) 10).lines
  (reader.feed reader.start b).2.toList.map fun r => r.toOption.map (·.x.down)

#guard decodedBoxes "{\"x\":1}\n{\"x\":\"y\"}\n{\"note\":0,\"x\":12}\n".toUTF8 == [some 1, none, some 12]

example (b : ByteArray) := decode_stream (α := Box1 (ULift.{1} Nat)) 10 b
