module

public import ExactJSON.DateTime
public import ExactJSON.CalendarLaws
meta import ExactJSON.Kill

public section

namespace ExactJSON

/-- Parsing is the grammar of dates and times kept to the canonical texts. -/
private theorem parse?_eq_some (s : String) (d : DateTime) :
    DateTime.parse? s = some d ↔ DateTime.read? s.toList = some (d, []) ∧ d.text = s := by
  constructor
  · intro h
    unfold DateTime.parse? at h
    split at h
    · rename_i d' hr
      split at h
      · cases h
        exact ⟨hr, ‹_›⟩
      · cases h
    · cases h
  · rintro ⟨hr, rfl⟩
    simp [DateTime.parse?, hr]

theorem dateTime_parse (s : String) (d : DateTime) : DateTime.parse? s = some d ↔ d.text = s :=
  (parse?_eq_some s d).trans ⟨And.right, fun h => ⟨h ▸ DateTime.read?_text d, h⟩⟩

theorem dateTime_read (s : String) (d : DateTime) :
    DateTime.parse? s = some d → DateTime.read? s.toList = some (d, []) :=
  fun h => ((parse?_eq_some s d).mp h).1

private theorem fromValue_dateTime (w : Value) (d : DateTime) :
    (fromValue? w : Except String DateTime) = .ok d ↔ w = .string d.text := by
  cases w with
  | string s =>
    rw [Value.string.injEq, @eq_comm _ s, ← dateTime_parse]
    show (match DateTime.parse? s with
      | some dt => pure dt
      | none => typeMismatch "a date-time, date or time in canonical RFC 3339 form" (.string s)) = _ ↔ _
    cases DateTime.parse? s <;> simp [pure, Except.pure, typeMismatch]
  | _ => simp [fromValue?, typeMismatch]

theorem codec_dateTime : ExactCodec (fun d : DateTime => Value.string d.text) := .of fun d =>
  ⟨rfl, fun w => fromValue_dateTime w d⟩

private theorem fromValue_localDate (w : Value) (d : LocalDate) :
    (fromValue? w : Except String LocalDate) = .ok d ↔
      (fromValue? w : Except String DateTime) = .ok (.localDate d) := by
  show (do
    match ← (fromValue? w : Except String DateTime) with
    | .localDate d => pure d
    | _ => typeMismatch "a date (YYYY-MM-DD)" w) = _ ↔ _
  generalize (fromValue? w : Except String DateTime) = r
  cases r with
  | error e => simp [bind, Except.bind]
  | ok dt => cases dt <;> simp [bind, Except.bind, pure, Except.pure, typeMismatch]

theorem codec_localDate : ExactCodec (fun d : LocalDate => Value.string d.text) := .of fun d =>
  ⟨rfl, fun w => (fromValue_localDate w d).trans (fromValue_dateTime w (.localDate d))⟩

private theorem fromValue_localTime (w : Value) (t : LocalTime) :
    (fromValue? w : Except String LocalTime) = .ok t ↔
      (fromValue? w : Except String DateTime) = .ok (.localTime t) := by
  show (do
    match ← (fromValue? w : Except String DateTime) with
    | .localTime t => pure t
    | _ => typeMismatch "a time of day (HH:MM:SS)" w) = _ ↔ _
  generalize (fromValue? w : Except String DateTime) = r
  cases r with
  | error e => simp [bind, Except.bind]
  | ok dt => cases dt <;> simp [bind, Except.bind, pure, Except.pure, typeMismatch]

theorem codec_localTime : ExactCodec (fun t : LocalTime => Value.string t.text) := .of fun t =>
  ⟨rfl, fun w => (fromValue_localTime w t).trans (fromValue_dateTime w (.localTime t))⟩

private theorem fromValue_localDateTime (w : Value) (dt : LocalDateTime) :
    (fromValue? w : Except String LocalDateTime) = .ok dt ↔
      (fromValue? w : Except String DateTime) = .ok (.localDateTime dt) := by
  show (do
    match ← (fromValue? w : Except String DateTime) with
    | .localDateTime dt => pure dt
    | _ => typeMismatch "a local date-time (no offset)" w) = _ ↔ _
  generalize (fromValue? w : Except String DateTime) = r
  cases r with
  | error e => simp [bind, Except.bind]
  | ok d => cases d <;> simp [bind, Except.bind, pure, Except.pure, typeMismatch]

theorem codec_localDateTime : ExactCodec (fun dt : LocalDateTime => Value.string dt.text) := .of fun dt =>
  ⟨rfl, fun w => (fromValue_localDateTime w dt).trans (fromValue_dateTime w (.localDateTime dt))⟩

private theorem fromValue_offsetDateTime (w : Value) (dt : OffsetDateTime) :
    (fromValue? w : Except String OffsetDateTime) = .ok dt ↔
      (fromValue? w : Except String DateTime) = .ok (.offsetDateTime dt) := by
  show (do
    match ← (fromValue? w : Except String DateTime) with
    | .offsetDateTime dt => pure dt
    | _ => typeMismatch "an offset date-time (with Z or ±HH:MM)" w) = _ ↔ _
  generalize (fromValue? w : Except String DateTime) = r
  cases r with
  | error e => simp [bind, Except.bind]
  | ok d => cases d <;> simp [bind, Except.bind, pure, Except.pure, typeMismatch]

theorem codec_offsetDateTime : ExactCodec (fun dt : OffsetDateTime => Value.string dt.text) := .of fun dt =>
  ⟨rfl, fun w => (fromValue_offsetDateTime w dt).trans (fromValue_dateTime w (.offsetDateTime dt))⟩

theorem dateTime_parse_rejects_none : kill% dateTime_parse (DateTime.parse? := fun _ => none) := by
  intro h
  cases (h (DateTime.localDate default).text (.localDate default)).mpr rfl

theorem dateTime_read_rejects_constant : kill% dateTime_read (DateTime.parse? := fun _ => some default) := by
  intro h
  have h := h "" default rfl
  rw [String.toList_empty] at h
  cases h

theorem codec_localDate_rejects_null : kill% codec_localDate (instToValueLocalDate := ⟨fun _ => .null⟩) := by
  intro h
  nomatch (h default).1

theorem codec_localDate_rejects_failure :
    kill% codec_localDate (instFromValueLocalDate := ⟨fun _ => .error "", id⟩) := by
  intro h
  cases ((h default).2.1 _).mpr rfl

theorem codec_localTime_rejects_null : kill% codec_localTime (instToValueLocalTime := ⟨fun _ => .null⟩) := by
  intro h
  nomatch (h default).1

theorem codec_localTime_rejects_failure :
    kill% codec_localTime (instFromValueLocalTime := ⟨fun _ => .error "", id⟩) := by
  intro h
  cases ((h default).2.1 _).mpr rfl

theorem codec_localDateTime_rejects_null : kill% codec_localDateTime (instToValueLocalDateTime := ⟨fun _ => .null⟩) := by
  intro h
  nomatch (h default).1

theorem codec_localDateTime_rejects_failure :
    kill% codec_localDateTime (instFromValueLocalDateTime := ⟨fun _ => .error "", id⟩) := by
  intro h
  cases ((h default).2.1 _).mpr rfl

theorem codec_offsetDateTime_rejects_null :
    kill% codec_offsetDateTime (instToValueOffsetDateTime := ⟨fun _ => .null⟩) := by
  intro h
  nomatch (h default).1

theorem codec_offsetDateTime_rejects_failure :
    kill% codec_offsetDateTime (instFromValueOffsetDateTime := ⟨fun _ => .error "", id⟩) := by
  intro h
  cases ((h default).2.1 _).mpr rfl

theorem codec_dateTime_rejects_null : kill% codec_dateTime (instToValueDateTime := ⟨fun _ => .null⟩) := by
  intro h
  nomatch (h default).1

theorem codec_dateTime_rejects_failure : kill% codec_dateTime (instFromValueDateTime := ⟨fun _ => .error "", id⟩) := by
  intro h
  cases ((h default).2.1 _).mpr rfl

theorem dateTime_read_applies : witness% dateTime_read :=
  ⟨_, .localDate default, (dateTime_parse _ _).mpr rfl⟩

end ExactJSON
