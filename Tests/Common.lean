module

/-! What the checks of `Tests` share. -/

public section

/-- Fails with the message unless the condition holds. -/
def expect (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)

/-- `n` copies of `s`. -/
def copies (n : Nat) (s : String) : String := String.join (List.replicate n s)
