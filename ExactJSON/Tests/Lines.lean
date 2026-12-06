module

import ExactJSON
import ExactJSON.FramingLaws
meta import ExactJSON

open ExactJSON

def shownResult : Except ReadError Value → String
  | .ok v => v.render
  | .error e => s!"error at {e.offset}: {e.message}"

def streamBytes (sp : Spelling) (chunks : List ByteArray) : List String × Option String :=
  let fed := chunks.foldl (fun (acc : Lines Reader × Array (Except ReadError Value)) c =>
      let r := Lines.feed Reader.step Reader.finish acc.1 c
      (r.1, acc.2 ++ r.2)) (Value.readStream sp 100, #[])
  (fed.2.toList.map shownResult, (Lines.finish Reader.step Reader.finish fed.1).map shownResult)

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

#guard (streamBytes .any [session.toUTF8]).1 == sessionLines.map fun l => shownResult (Value.read .any 100 l.toUTF8)

#guard (streamBytes .any [session.toUTF8]).1 ==
  ["{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\"}}",
    "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}",
    "error at 34: no text of this spelling goes on with this character",
    "error at 0: the text ends early",
    "{\"id\":3,\"jsonrpc\":\"2.0\",\"method\":\"tools/call\",\"params\":{\"arguments\":{\"text\":\"héllo\"}}}"]

#guard (streamBytes .any [session.toUTF8]).2 == none

#guard (streamBytes .any (cutAt session.toUTF8 [1, 1, 38, 1, 49, 1, 59, 1, 1, 78, 6, 1])) ==
  streamBytes .any [session.toUTF8]

def small : ByteArray := "1\n[2,\"é\"]\n{}x\n\n".toUTF8

#guard (List.range (small.size + 1)).all fun i =>
  (List.range (small.size + 1 - i)).all fun j =>
    streamBytes .any (cutAt small [i, j]) == streamBytes .any [small]

#guard streamBytes .any [small] == (["1", "[2,\"é\"]", "error at 2: no text of this spelling goes on with this character",
  "error at 0: the text ends early"], none)

#guard streamBytes .any ["{\"a\":1}\n{\"b\":".toUTF8] ==
  (["{\"a\":1}"], some "error at 5: the text ends early")

#guard streamBytes .any ["{\"a\":1}\n{\"b\":2}".toUTF8] == (["{\"a\":1}"], some "{\"b\":2}")

#guard streamBytes .canonical ["{\"a\":1}\n{\"a\": 1}\n".toUTF8] ==
  (["{\"a\":1}", "error at 5: no text of this spelling goes on with this character"], none)

def decodedNats (b : ByteArray) : List (Except String Nat) :=
  (Lines.feed Reader.stepText Reader.decode (Lines.start (Reader.start .canonical 10)) b).2.toList

#guard (decodedNats "1\n2\n\"x\"\n7\n".toUTF8).map (·.toOption) == [some 1, some 2, none, some 7]

#guard (decodedNats "1\n2\n\"x\"\n7\n".toUTF8).map (·.toOption) ==
  ["1", "2", "\"x\"", "7"].map fun l => (decode (α := Nat) 10 l.toUTF8).toOption

example (l : Lines Reader) (b : ByteArray) := Lines.feed_eq Reader.step Reader.finish l b

example (sp : Spelling) (b : ByteArray) (vs : Array Value) (h : ∀ x ∈ b.data.toList.getLast?, x = 10) :=
  readLines_stream sp 100 b vs h

example (l : List UInt8) := decode_stream (α := Nat) 10 l

instance : FromValue (ULift.{1} Nat) where
  fromValue? v :=
    match (fromValue? v : Except String Nat) with
    | .ok n => .ok ⟨n⟩
    | .error e => .error e

structure Box1 (α : Type 1) where
  x : α

derive_json FromValue for Box1

def decodedBoxes (b : ByteArray) : List (Option Nat) :=
  (Lines.feed Reader.stepText (Reader.decode (α := Box1 (ULift.{1} Nat))) (Lines.start (Reader.start .canonical 10))
    b).2.toList.map fun r => r.toOption.map (·.x.down)

#guard decodedBoxes "{\"x\":1}\n{\"x\":\"y\"}\n{\"note\":0,\"x\":12}\n".toUTF8 == [some 1, none, some 12]

example (l : List UInt8) := decode_stream (α := Box1 (ULift.{1} Nat)) 10 l
