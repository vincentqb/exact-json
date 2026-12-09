module

public import ExactJSON.Value

@[expose] public section

namespace ExactJSON

def isLeapYear (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

def daysInMonth (y m : Nat) : Nat :=
  if m == 2 then (if isLeapYear y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

def LocalDate.Valid (year month day : Nat) : Prop :=
  year ≤ 9999 ∧ 1 ≤ month ∧ month ≤ 12 ∧ 1 ≤ day ∧ day ≤ daysInMonth year month

instance (year month day : Nat) : Decidable (LocalDate.Valid year month day) :=
  inferInstanceAs (Decidable (_ ∧ _))

def LocalTime.Valid (hour minute second nanosecond : Nat) : Prop :=
  hour ≤ 23 ∧ minute ≤ 59 ∧ second ≤ 60 ∧ nanosecond < 1000000000

instance (hour minute second nanosecond : Nat) : Decidable (LocalTime.Valid hour minute second nanosecond) :=
  inferInstanceAs (Decidable (_ ∧ _))

structure LocalDate where
  year : Nat
  month : Nat
  day : Nat
  valid : LocalDate.Valid year month day := by decide
  deriving DecidableEq, Repr

structure LocalTime where
  hour : Nat
  minute : Nat
  second : Nat
  nanosecond : Nat := 0
  valid : LocalTime.Valid hour minute second nanosecond := by decide
  deriving DecidableEq, Repr

structure LocalDateTime where
  date : LocalDate
  time : LocalTime
  deriving DecidableEq, Repr

structure OffsetDateTime where
  date : LocalDate
  time : LocalTime
  offsetMinutes : Int := 0
  valid : offsetMinutes.natAbs < 24 * 60 := by decide
  deriving DecidableEq, Repr

inductive DateTime where
  | offsetDateTime (dt : OffsetDateTime)
  | localDateTime (dt : LocalDateTime)
  | localDate (d : LocalDate)
  | localTime (t : LocalTime)
  deriving DecidableEq, Repr

instance : Inhabited LocalDate := ⟨{ year := 1970, month := 1, day := 1 }⟩
instance : Inhabited LocalTime := ⟨{ hour := 0, minute := 0, second := 0 }⟩
instance : Inhabited LocalDateTime := ⟨{ date := default, time := default }⟩
instance : Inhabited OffsetDateTime := ⟨{ date := default, time := default }⟩
instance : Inhabited DateTime := ⟨.localDate default⟩

namespace Calendar

def pad (width n : Nat) : String :=
  String.ofList (List.replicate (width - (Nat.toDigits 10 n).length) '0' ++ Nat.toDigits 10 n)

def fraction (nanosecond : Nat) : String :=
  if nanosecond = 0 then "" else "." ++ String.ofList ((pad 9 nanosecond).toList.reverse.dropWhile (· = '0')).reverse

def offset (minutes : Int) : String :=
  if minutes = 0 then "Z"
  else (if minutes < 0 then "-" else "+") ++ pad 2 (minutes.natAbs / 60) ++ ":" ++ pad 2 (minutes.natAbs % 60)

end Calendar

def LocalDate.text (d : LocalDate) : String :=
  Calendar.pad 4 d.year ++ "-" ++ Calendar.pad 2 d.month ++ "-" ++ Calendar.pad 2 d.day

def LocalTime.text (t : LocalTime) : String :=
  Calendar.pad 2 t.hour ++ ":" ++ Calendar.pad 2 t.minute ++ ":" ++ Calendar.pad 2 t.second ++ Calendar.fraction t.nanosecond

def LocalDateTime.text (dt : LocalDateTime) : String := dt.date.text ++ "T" ++ dt.time.text

def OffsetDateTime.text (dt : OffsetDateTime) : String :=
  dt.date.text ++ "T" ++ dt.time.text ++ Calendar.offset dt.offsetMinutes

def DateTime.text : DateTime → String
  | .offsetDateTime dt => dt.text
  | .localDateTime dt => dt.text
  | .localDate d => d.text
  | .localTime t => t.text

/-! ### Reading

One grammar of dates and times, by which every format that has them reads them: RFC 3339's
(https://www.rfc-editor.org/rfc/rfc3339), whose rule names are in brackets, with the spellings that a format adds to
it. A function reads a rule at the head of the input and gives what it reads and the rest. -/

namespace Calendar

/-- The value of the decimal digits `ds`; none when one is not a digit. -/
def digits? (ds : List Char) : Option Nat :=
  if ds.all Char.isDigit then some (Rfc8259.digitsValue ds) else none

/-- The nanoseconds of the digits of a fraction of a second [time-secfrac]: its first nine digits. -/
def nanoseconds (ds : List Char) : Nat := Rfc8259.digitsValue ((ds ++ List.replicate 9 '0').take 9)

/-- `":" time-second [ time-secfrac ]` at the head of `s`, when it is there: the seconds, the nanoseconds and the
rest; else 0, 0 and `s`, as TOML 1.1.0 lets seconds be left out. -/
def seconds (s : List Char) : Nat × Nat × List Char :=
  match s with
  | ':' :: a :: b :: r =>
    match digits? [a, b], r with
    | some second, '.' :: c :: t =>
      if c.isDigit then (second, nanoseconds (c :: t.takeWhile Char.isDigit), t.dropWhile Char.isDigit)
      else (second, 0, r)
    | some second, _ => (second, 0, r)
    | none, _ => (0, 0, s)
  | _ => (0, 0, s)

/-- [time-offset] at the head of `s`: `Z` or `z`, or a sign, hours and minutes [time-numoffset]; the offset in
minutes, and the rest. -/
def offset? : List Char → Option (Int × List Char)
  | 'Z' :: r => some (0, r)
  | 'z' :: r => some (0, r)
  | c :: h₁ :: h₂ :: ':' :: m₁ :: m₂ :: r =>
    if c == '+' || c == '-' then
      match digits? [h₁, h₂], digits? [m₁, m₂] with
      | some hours, some minutes =>
        if hours ≤ 23 ∧ minutes ≤ 59 then
          some ((if c == '-' then -1 else 1) * ((hours * 60 + minutes : Nat) : Int), r)
        else none
      | _, _ => none
    else none
  | _ => none

end Calendar

/-- [full-date] at the head of `s`, a valid date: the date and the rest. -/
def LocalDate.read? : List Char → Option (LocalDate × List Char)
  | y₁ :: y₂ :: y₃ :: y₄ :: '-' :: m₁ :: m₂ :: '-' :: d₁ :: d₂ :: r =>
    match Calendar.digits? [y₁, y₂, y₃, y₄], Calendar.digits? [m₁, m₂], Calendar.digits? [d₁, d₂] with
    | some year, some month, some day =>
      if v : LocalDate.Valid year month day then some (⟨year, month, day, v⟩, r) else none
    | _, _, _ => none
  | _ => none

/-- [partial-time] at the head of `s`, a valid time: the time, its seconds 0 when they are left out, and the rest. -/
def LocalTime.read? : List Char → Option (LocalTime × List Char)
  | h₁ :: h₂ :: ':' :: m₁ :: m₂ :: r =>
    match Calendar.digits? [h₁, h₂], Calendar.digits? [m₁, m₂] with
    | some hour, some minute =>
      if v : LocalTime.Valid hour minute (Calendar.seconds r).1 (Calendar.seconds r).2.1 then
        some (⟨hour, minute, (Calendar.seconds r).1, (Calendar.seconds r).2.1, v⟩, (Calendar.seconds r).2.2)
      else none
    | _, _ => none
  | _ => none

/-- A date or time at the head of `s`: a full date, then `T`, `t` or a space and a partial time, then a time
offset, the last two each optional, or a partial time alone. That is RFC 3339's [date-time], with the space its note
allows between date and time, and the local date-times, dates and times of TOML 1.1.0, whose seconds may be left
out. The date or time, and the rest. -/
def DateTime.read? (s : List Char) : Option (DateTime × List Char) :=
  match LocalDate.read? s with
  | some (d, c :: r) =>
    match (if c == 'T' || c == 't' || c == ' ' then LocalTime.read? r else none) with
    | some (t, u) =>
      match Calendar.offset? u with
      | some (o, w) => if h : o.natAbs < 24 * 60 then some (.offsetDateTime ⟨d, t, o, h⟩, w) else none
      | none => some (.localDateTime ⟨d, t⟩, u)
    | none => some (.localDate d, c :: r)
  | some (d, []) => some (.localDate d, [])
  | none => (LocalTime.read? s).map fun p => (.localTime p.1, p.2)

end ExactJSON
