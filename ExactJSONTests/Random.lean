module

public import ExactJSON.Solution

public section

open ExactJSON

def nextSeed (s : Nat) : Nat := (6364136223846793005 * s + 1442695040888963407) % 2 ^ 64

def draw (n : Nat) : StateM Nat Nat := modifyGet fun s => let s := nextSeed s; (s / 2 ^ 33 % n, s)

def randomKeys : Array String := #["a", "b", "c", "", "~", "/", "a/b", "~1"]

def randomScalars : Array Value :=
  #[.null, .boolean true, .boolean false, .integer 0, .integer 1, .integer (-7), .string "", .string "x",
    (((Value.reader 1).run "1.0".toUTF8).toOption.getD .null),
    (((Value.reader 1).run "1.5e300".toUTF8).toOption.getD .null)]

def randomScalar : StateM Nat Value := return randomScalars[← draw randomScalars.size]!

def randomValue : Nat → StateM Nat Value
  | 0 => randomScalar
  | d + 1 => do
    match ← draw 3 with
    | 0 => return .array (← (List.range (← draw 6)).mapM fun _ => randomValue d).toArray
    | 1 => return Value.tableOf (← (List.range (← draw 6)).mapM fun _ => return (randomKeys[← draw randomKeys.size]!,
      ← randomValue d))
    | _ => randomScalar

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
