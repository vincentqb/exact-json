module

public import ExactJSON.Codec
public import ExactJSON.Calendar

@[expose] public section

namespace ExactJSON

/-- The date or time that `DateTime.read?` reads from all of `s`, when `s` is its text. -/
def DateTime.parse? (s : String) : Option DateTime :=
  match DateTime.read? s.toList with
  | some (d, []) => if d.text = s then some d else none
  | _ => none

instance : ToValue DateTime := ⟨fun d => .string d.text⟩
instance : FromValue DateTime where
  fromValue?
    | .string s => match DateTime.parse? s with
      | some dt => pure dt
      | none => typeMismatch "a date-time, date or time in canonical RFC 3339 form" (.string s)
    | v => typeMismatch "a date-time string" v

instance : ToValue OffsetDateTime := ⟨fun dt => .string dt.text⟩
instance : FromValue OffsetDateTime where
  fromValue? v := do
    match ← (fromValue? v : Except String DateTime) with
    | .offsetDateTime dt => pure dt
    | _ => typeMismatch "an offset date-time (with Z or ±HH:MM)" v

instance : ToValue LocalDateTime := ⟨fun dt => .string dt.text⟩
instance : FromValue LocalDateTime where
  fromValue? v := do
    match ← (fromValue? v : Except String DateTime) with
    | .localDateTime dt => pure dt
    | _ => typeMismatch "a local date-time (no offset)" v

instance : ToValue LocalDate := ⟨fun d => .string d.text⟩
instance : FromValue LocalDate where
  fromValue? v := do
    match ← (fromValue? v : Except String DateTime) with
    | .localDate d => pure d
    | _ => typeMismatch "a date (YYYY-MM-DD)" v

instance : ToValue LocalTime := ⟨fun t => .string t.text⟩
instance : FromValue LocalTime where
  fromValue? v := do
    match ← (fromValue? v : Except String DateTime) with
    | .localTime t => pure t
    | _ => typeMismatch "a time of day (HH:MM:SS)" v

instance : NotNull DateTime := ⟨fun _ h => nomatch h⟩
instance : NotNull OffsetDateTime := ⟨fun _ h => nomatch h⟩
instance : NotNull LocalDateTime := ⟨fun _ h => nomatch h⟩
instance : NotNull LocalDate := ⟨fun _ h => nomatch h⟩
instance : NotNull LocalTime := ⟨fun _ h => nomatch h⟩

end ExactJSON
