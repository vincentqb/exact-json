module

public section

def expect (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)

def copies (n : Nat) (s : String) : String := String.join (List.replicate n s)
