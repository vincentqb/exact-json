module

public import ExactJSON
meta import ExactJSON.Derive

public section

namespace TableTests

open ExactJSON

example : Value.tableOf [] = .table .nil := by simp only [Value.reduceTableOf]

example : Value.tableOf [("name", .string "x")] = .table (.cons "name" rfl (.string "x") .nil) := by
  simp only [Value.reduceTableOf]

example (v w : Value) : ∃ ms, Value.tableOf [("a", v), ("b", w)] = .table ms ∧ ms.toList = [("a", v), ("b", w)] := by
  simp only [Value.reduceTableOf]
  exact ⟨_, rfl, rfl⟩

example (v w : Value) : (Value.tableOf [("a", v), ("b", w)]).get? "b" = some w := by
  simp only [Value.reduceTableOf]; rfl

example (v w : Value) : (Value.tableOf [("a", v), ("b", w)]).get? "c" = none := by
  simp only [Value.reduceTableOf]; rfl

example (h : (Value.tableOf [("a", .null), ("b", .null)]).Part (Value.tableOf [("a", .null)])) : False := by
  simp only [Value.reduceTableOf] at h
  cases h with
  | table m => cases m with
    | keep _ m => cases m
    | drop m => cases m

structure Named where
  name : String
  size? : Option Nat

derive_json ToValue, FromValue for Named

example : ((fromValue? (Value.tableOf []) : Except String Named) matches .error _) = true := by
  simp only [Value.reduceTableOf]; decide

example : ((fromValue? (Value.tableOf [("name", .string "x"), ("size", .integer 3)]) : Except String Named)
    matches .ok _) = true := by
  simp only [Value.reduceTableOf]; decide

example (v : Value) : (Value.tableOf [("b", v), ("a", .null)]).get? "b" = some v := by
  fail_if_success simp only [Value.reduceTableOf]
  simp [get?_tableOf]

example {v w : Value} (h : write v = write w) : v = w := write_inj.mp h

example {v w : Value} (h : v.render = w.render) : v = w := Value.render_inj.mp h

end TableTests
