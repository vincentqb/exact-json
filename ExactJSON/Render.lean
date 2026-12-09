module

public import ExactJSON.Value
public import ExactJSON.Canonical
public import ExactJSON.Printer

@[expose] public section

namespace ExactJSON

def pushChar (out : String) (c : Char) : String :=
  if c == '"' then out ++ "\\\""
  else if c == '\\' then out ++ "\\\\"
  else if !mustEscape c then out.push c
  else if c == '\x08' then out ++ "\\b"
  else if c == '\t' then out ++ "\\t"
  else if c == '\n' then out ++ "\\n"
  else if c == '\x0c' then out ++ "\\f"
  else if c == '\r' then out ++ "\\r"
  else ((((out ++ "\\u").push (hexChar (c.toNat / 4096 % 16))).push (hexChar (c.toNat / 256 % 16))).push
    (hexChar (c.toNat / 16 % 16))).push (hexChar (c.toNat % 16))

def pushString (out s : String) : String :=
  (s.foldl pushChar (out.push '"')).push '"'

namespace Value

mutual

def renderTo (out : String) : Value → String
  | .null => out ++ "null"
  | .string s => pushString out s
  | .integer n => out ++ intText n
  | .decimal d => out ++ decimalText d
  | .boolean b => out ++ if b then "true" else "false"
  | .array ⟨items⟩ => (renderItems (out.push '[') items).push ']'
  | .table members => (renderMembers (out.push '{') members).push '}'

def renderItems (out : String) : List Value → String
  | [] => out
  | [v] => renderTo out v
  | v :: rest => renderItems ((renderTo out v).push ',') rest

def renderMembers {lo : Option String} (out : String) : Members lo → String
  | .nil => out
  | .cons k _ v .nil => renderTo ((pushString out k).push ':') v
  | .cons k _ v rest => renderMembers ((renderTo ((pushString out k).push ':') v).push ',') rest

end

def render (v : Value) : String := renderTo "" v

def renderLines (vs : Array Value) : String :=
  vs.foldl (fun out v => (renderTo out v).push '\n') ""

def renderSeq (vs : Array Value) : String :=
  vs.foldl (fun out v => (renderTo (out.push '\x1e') v).push '\n') ""

end Value

end ExactJSON
