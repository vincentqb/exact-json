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

@[specialize] def renderToWith (number : Decimal → String) (out : String) : Value → String
  | .null => out ++ "null"
  | .string s => pushString out s
  | .integer n => out ++ intText n
  | .decimal d => out ++ number d
  | .boolean b => out ++ if b then "true" else "false"
  | .array ⟨items⟩ => (renderItemsWith number (out.push '[') items).push ']'
  | .table members => (renderMembersWith number (out.push '{') members).push '}'

@[specialize] def renderItemsWith (number : Decimal → String) (out : String) : List Value → String
  | [] => out
  | [v] => renderToWith number out v
  | v :: rest => renderItemsWith number ((renderToWith number out v).push ',') rest

@[specialize] def renderMembersWith (number : Decimal → String) {lo : Option String} (out : String) :
    Members lo → String
  | .nil => out
  | .cons k _ v .nil => renderToWith number ((pushString out k).push ':') v
  | .cons k _ v rest =>
    renderMembersWith number ((renderToWith number ((pushString out k).push ':') v).push ',') rest

end

@[specialize] def renderWith (number : Decimal → String) (v : Value) : String := renderToWith number "" v

def render (v : Value) : String := renderWith decimalText v

end Value

end ExactJSON
