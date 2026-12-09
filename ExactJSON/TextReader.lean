module

public import ExactJSON.Canonical
public import ExactJSON.Utf8

/-!
What the readers of other formats, those of `yaml/` and `toml/`, share. Each reads the characters of a UTF-8 text by
a function for each relation, within a bound on the depth of the value, and refuses a text at the byte offset of what
it concerns (`ReadError.atRest`). What a function leaves of its input is a `Rest`; `readUtf8` reads the bytes as a
text, and reads exactly what the format's relations hold when the reader of the text does (`readUtf8_iff`). The last
lemmas bound the depth of an array or a table by its items' or its members', and tell members apart by their keys.
-/

@[expose] public section

namespace ExactJSON

/-! ### Reading characters -/

/-- What a function leaves of its input `s₀`: a list no longer than `s₀`. -/
abbrev Rest (s₀ : List Char) : Type := {r : List Char // r.length ≤ s₀.length}

theorem lex_left {a b i j : Nat} (h : a < b) : Prod.Lex (· < ·) (· < ·) (a, i) (b, j) := Prod.Lex.left _ _ h

theorem lex_right {a b i j : Nat} (h : a ≤ b) (hij : i < j) : Prod.Lex (· < ·) (· < ·) (a, i) (b, j) := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ hij

theorem dropWhile_length_le (p : Char → Bool) (s : List Char) : (s.dropWhile p).length ≤ s.length :=
  (List.dropWhile_suffix p).length_le

/-! ### Bytes -/

/-- The number of bytes of the UTF-8 encoding of `cs`. -/
def utf8Length (cs : List Char) : Nat := cs.foldl (fun n c => n + c.utf8Size) 0

/-- The offset of the first byte from `i` on at which `b` stops being UTF-8, after the bytes that `st` holds. -/
def utf8Stop (b : ByteArray) (i : Nat) (st : Utf8.State) : Nat :=
  if h : i < b.size then
    match Utf8.step st b[i] with
    | none => i
    | some (st', _) => utf8Stop b (i + 1) st'
  else i
termination_by b.size - i

/-- The error `message` about the rest `r` of the text `cs`, at the byte offset of `r`. -/
def ReadError.atRest (cs r : List Char) (message : String) : ReadError := ⟨utf8Length cs - utf8Length r, message⟩

/-- The value that the bytes `b` hold as the text that `text` reads, or why `text` refuses it; when `b` is not UTF-8,
an error at the byte at which it stops being UTF-8. -/
def readUtf8 (b : ByteArray) (text : List Char → Except ReadError Value) : Except ReadError Value :=
  match String.fromUTF8? b with
  | some s => text s.toList
  | none => .error ⟨utf8Stop b 0 .idle, "not UTF-8"⟩

/-- Bytes read as a value exactly when they are the UTF-8 encoding of a text that holds it by `Text`, no deeper than
`d`, when `text` reads exactly the values that a text holds no deeper than `d`. -/
theorem readUtf8_iff {text : List Char → Except ReadError Value} {Text : List Char → Value → Prop} {d : Nat}
    {b : ByteArray} {v : Value} (h : ∀ {cs w}, text cs = .ok w ↔ Text cs w ∧ w.depth ≤ d) :
    readUtf8 b text = .ok v ↔ (∃ s, String.fromUTF8? b = some s ∧ Text s.toList v) ∧ v.depth ≤ d := by
  unfold readUtf8
  cases String.fromUTF8? b <;> simp [h]

/-! ### Depth and keys -/

theorem itemsDepth_le {d : Nat} {xs : List Value} (h : ∀ x ∈ xs, x.depth ≤ d) : itemsDepth xs ≤ d := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y xs ih =>
    simp only [itemsDepth]
    exact Nat.max_le.mpr ⟨h y List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem membersDepth_le {d : Nat} {ms : List (String × Value)} (h : ∀ m ∈ ms, m.2.depth ≤ d) :
    membersDepth ms ≤ d := by
  induction ms with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    obtain ⟨k, v⟩ := m
    simp only [membersDepth]
    exact Nat.max_le.mpr ⟨h (k, v) List.mem_cons_self, ih fun m hm => h m (List.mem_cons_of_mem _ hm)⟩

theorem le_itemsDepth {xs : List Value} {x : Value} (h : x ∈ xs) : x.depth ≤ itemsDepth xs := by
  induction xs with
  | nil => cases h
  | cons y xs ih =>
    simp only [itemsDepth]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem le_membersDepth {ms : List (String × Value)} {m : String × Value} (h : m ∈ ms) :
    m.2.depth ≤ membersDepth ms := by
  induction ms with
  | nil => cases h
  | cons p ms ih =>
    obtain ⟨k, v⟩ := p
    simp only [membersDepth]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem eq_of_mem_of_key {β : Type} {l : List (String × β)} (h : (l.map (·.1)).Nodup) :
    ∀ {a b : String × β}, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
  induction l with
  | nil => intro a b ha; cases ha
  | cons x l ih =>
    intro a b ha hb hab
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd hab.symm (h.1 b hb')
    · exact absurd hab (h.1 a ha')
    · exact ih h.2 ha' hb' hab

end ExactJSON
