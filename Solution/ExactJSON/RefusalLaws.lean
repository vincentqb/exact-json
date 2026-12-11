module

public import Solution.ExactJSON.ScannerLaws
public import Solution.ExactJSON.PairedLaws

/-!
What the scanner refuses for the bound, a JSON text of a value deeper than it goes on with; what it refuses as a name
that its table has, a JSON text whose strings pair goes on with, but no JSON text of a value; and what it refuses as
leaving a surrogate unpaired, a JSON text goes on with: the reasons `refusal` and `refusalRange` give, that
`reader_run` needs of `readSpec`'s `depth`, `name` and `surrogate`.

The bound: only opening a frame looks at the budget, so from more budget each step goes as it went (`step_shift`), and
where no frame opens refuses what it refused (`step_shift_eq`); a run from a higher bound reaches the state with that
much more budget (`run_shift`). With one more, the frame that the bound refuses opens, and some characters after it
complete a JSON text (`alive_run`). A name: the scanner refuses it still from as much more budget as a JSON text of a
value that went on with it would need (`text_run`), so there is none.

The JSON texts that go on are built by RFC 8259's grammar from what the scanner holds of the characters read (`Inv`):
the string that they end in, closed, then `:null` and the object's closer when it is a name (`string_plain`), then
each frame's closer, with the items or members before it, which pair as they hold values (`outer_plain`). Any escape
`\uXXXX` is a unit by RFC 8259's grammar, surrogates included: the escape that `c` goes on with takes zeros for its
other hex digits; after a high surrogate, `c` is a character of the string or closes it; after its backslash, `c` is
an escape's.
-/

public section

namespace ExactJSON

namespace Scan

open Rfc8259 (Tree Units Quoted Node Items Fields Plain Paired PairedItems PairedFields Text Ws decodeUtf16 hexValue?
  unescape? utf16 items_of_elements fields_of_pairs quoted_of_str units_of_chars)

/-! ### More budget -/

/-- The state with `k` more budget. -/
private def shift (k : Nat) (st : State) : State := { st with budget := st.budget + k }

@[simp] private theorem shift_mk (k b : Nat) (fs : List Frame) (r : Option Value) (m : Mode) :
    shift k ⟨b, fs, r, m⟩ = ⟨b + k, fs, r, m⟩ := rfl

private theorem deliver_shift (k : Nat) (st : State) (v : Value) : deliver (shift k st) v = shift k (deliver st v) := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

private theorem closeArray_shift (k : Nat) (st : State) : closeArray (shift k st) = (closeArray st).map (shift k) := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs =>
    cases f with
    | array items =>
      simp only [shift_mk, closeArray, Option.map_some, ← deliver_shift]
      rw [Nat.add_right_comm]
    | table => rfl

private theorem closeTable_shift (k : Nat) (st : State) : closeTable (shift k st) = (closeTable st).map (shift k) := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs =>
    cases f with
    | array items => rfl
    | table =>
      simp only [shift_mk, closeTable, Option.map_some, ← deliver_shift]
      rw [Nat.add_right_comm]

private theorem stepAfter_shift (k : Nat) (st : State) (c : Char) :
    stepAfter (shift k st) c = (stepAfter st c).map (shift k) := by
  rcases st with ⟨b, fs, r, m⟩
  by_cases hg : gap c = true
  · simp [stepAfter, hg]
  · cases fs with
    | nil => simp [stepAfter, hg]
    | cons f fs =>
      cases f with
      | array items =>
        have := closeArray_shift k ⟨b, .array items :: fs, r, m⟩
        simp only [shift_mk] at this
        by_cases h1 : c = ',' <;> by_cases h2 : c = ']' <;> simp [stepAfter, hg, h1, h2, this]
      | table ms keys key =>
        have := closeTable_shift k ⟨b, .table ms keys key :: fs, r, m⟩
        simp only [shift_mk] at this
        by_cases h1 : c = ',' <;> by_cases h2 : c = '}' <;> simp [stepAfter, hg, h1, h2, this]

private theorem stepKey_shift (k : Nat) (st : State) (c : Char) :
    stepKey (shift k st) c = (stepKey st c).map (shift k) := by
  rcases st with ⟨b, fs, r, m⟩
  by_cases hg : gap c = true
  · simp [stepKey, hg]
  · by_cases h1 : c = '"'
    · simp [stepKey, h1]
    · by_cases h2 : c = '}'
      · subst h2
        have := closeTable_shift k ⟨b, fs, r, m⟩
        simp only [shift_mk] at this
        cases fs with
        | nil => simp [stepKey]
        | cons f fs =>
          cases f with
          | array items => simp [stepKey]
          | table ms keys key =>
            cases ms with
            | nil => simp [stepKey, this]
            | cons x ms => simp [stepKey]
      · simp [stepKey, hg, h1, h2]

private theorem stepColon_shift (k : Nat) (st : State) (c : Char) :
    stepColon (shift k st) c = (stepColon st c).map (shift k) := by
  rcases st with ⟨b, fs, r, m⟩
  by_cases hg : gap c = true <;> by_cases h1 : c = ':' <;> simp [stepColon, hg, h1]

private theorem stepLiteral_shift (k : Nat) (st : State) (w : Word) (n : Nat) (c : Char) :
    stepLiteral (shift k st) w n c = (stepLiteral st w n c).map (shift k) := by
  unfold stepLiteral
  split
  · split
    · split
      · simp [deliver_shift]
      · rcases st with ⟨b, fs, r, m⟩
        rfl
    · rfl
  · rfl

private theorem closeKey_shift (k : Nat) (st : State) (s : String) :
    closeKey (shift k st) s = (closeKey st s).map (shift k) := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs =>
    cases f with
    | array => rfl
    | table ms keys key =>
      simp only [shift_mk, closeKey, Option.map_map]
      rfl

private theorem stepString_shift (k : Nat) (st : State) (key : Bool) (held : String) (e : Escape) (c : Char) :
    stepString (shift k st) key held e c = (stepString st key held e c).map (shift k) := by
  have hstr : strStep (shift k st) key held e c = (strStep st key held e c).map (shift k) := by
    rcases st with ⟨b, fs, r, m⟩
    simp only [strStep, shift_mk, Option.map_map]
    rfl
  have hclose : closeString (shift k st) key held = (closeString st key held).map (shift k) := by
    cases key with
    | true => exact closeKey_shift k st held
    | false => simp [closeString, deliver_shift]
  cases e with
  | none =>
    by_cases hq : c = '"'
    · simp only [stepString, hq, ite_true]
      exact hclose
    · simp only [stepString, hq, ite_false]
      exact hstr
  | _ => exact hstr

private theorem stepNumber_shift (k : Nat) (st : State) (n : Num) (c : Char) :
    stepNumber (shift k st) n c = (stepNumber st n c).map (shift k) := by
  rcases st with ⟨b, fs, r, m⟩
  rw [shift_mk]
  by_cases hn : isNumberChar c = true
  · simp only [stepNumber, hn, ite_true, Option.map_map]
    rfl
  · simp only [stepNumber, hn, Bool.false_eq_true, ite_false]
    cases n.value? with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      have := deliver_shift k ⟨b, fs, r, .value⟩ v
      simp only [shift_mk] at this
      rw [this, stepAfter_shift]

private theorem openFrame_shift (k : Nat) {st st' : State} {f : Frame} {m : Mode} (h : openFrame st f m = some st') :
    openFrame (shift k st) f m = some (shift k st') := by
  rcases st with ⟨b, fs, r, m'⟩
  rw [shift_mk]
  by_cases hb : 0 < b
  · simp only [openFrame, hb, ite_true, Option.some.injEq] at h
    subst h
    simp only [openFrame, shift_mk, Option.some.injEq, State.mk.injEq, and_true,
      show 0 < b + k by omega, ite_true]
    omega
  · simp [openFrame, hb] at h

private theorem startValue_shift (k : Nat) {st st' : State} {c : Char} (h : startValue st c = some st') :
    startValue (shift k st) c = some (shift k st') := by
  rcases st with ⟨b, fs, r, m⟩
  rw [shift_mk]
  unfold startValue at h ⊢
  by_cases c1 : c = 'n'
  · simp only [c1, ite_true, Option.some.injEq] at h ⊢
    subst h
    rfl
  by_cases c2 : c = 't'
  · subst c2
    simp only [Char.reduceEq, ite_true, ite_false, Option.some.injEq] at h ⊢
    subst h
    rfl
  by_cases c3 : c = 'f'
  · subst c3
    simp only [Char.reduceEq, ite_true, ite_false, Option.some.injEq] at h ⊢
    subst h
    rfl
  by_cases c4 : c = '"'
  · subst c4
    simp only [Char.reduceEq, ite_true, ite_false, Option.some.injEq] at h ⊢
    subst h
    rfl
  by_cases c5 : c = '['
  · subst c5
    simp only [Char.reduceEq, ite_true, ite_false] at h ⊢
    exact openFrame_shift k h
  by_cases c6 : c = '{'
  · subst c6
    simp only [Char.reduceEq, ite_true, ite_false] at h ⊢
    exact openFrame_shift k h
  simp only [c1, c2, c3, c4, c5, c6, ite_false, Option.map_eq_some_iff] at h ⊢
  obtain ⟨n, hn, rfl⟩ := h
  exact ⟨n, hn, rfl⟩

private theorem stepValue_shift (k : Nat) {st st' : State} {c : Char} (h : stepValue st c = some st') :
    stepValue (shift k st) c = some (shift k st') := by
  rcases st with ⟨b, fs, r, m⟩
  by_cases hg : gap c = true
  · simp only [stepValue, hg, ite_true, Option.some.injEq] at h ⊢
    subst h
    rfl
  · by_cases h1 : c = ']'
    · subst h1
      have := closeArray_shift k ⟨b, fs, r, m⟩
      simp only [shift_mk] at this
      rw [shift_mk]
      cases fs with
      | nil => simp [stepValue] at h
      | cons f fs =>
        cases f with
        | array items =>
          cases items with
          | nil =>
            simp only [stepValue, hg, Bool.false_eq_true, ite_false, ite_true] at h ⊢
            rw [this, h]
            rfl
          | cons x items => simp [stepValue] at h
        | table => simp [stepValue] at h
    · simp only [stepValue, hg, h1, Bool.false_eq_true, ite_false] at h ⊢
      exact startValue_shift k h

/-- Where no frame opens, a step goes from `k` more budget as it went, to the state with `k` more budget, and refuses
what it refused. -/
private theorem step_shift_eq (k : Nat) {st : State} (hm : st.mode ≠ .value) (c : Char) :
    step (shift k st) c = (step st c).map (shift k) := by
  rcases st with ⟨b, fs, r, m⟩
  cases m with
  | value => exact absurd rfl hm
  | key => exact stepKey_shift k _ c
  | colon => exact stepColon_shift k _ c
  | after => exact stepAfter_shift k _ c
  | literal w n => exact stepLiteral_shift k _ w n c
  | number n => exact stepNumber_shift k _ n c
  | string key held e => exact stepString_shift k _ key held e c

/-- Each step that the scanner takes, it takes from `k` more budget, to the state with `k` more budget. -/
private theorem step_shift (k : Nat) {st st' : State} {c : Char} (h : step st c = some st') :
    step (shift k st) c = some (shift k st') := by
  by_cases hm : st.mode = .value
  · rcases st with ⟨b, fs, r, m⟩
    simp only at hm
    subst hm
    exact stepValue_shift k h
  · rw [step_shift_eq k hm, h]
    rfl

/-- So does each run. -/
private theorem run_shift (k : Nat) : ∀ {cs : List Char} {st st' : State}, run st cs = some st' →
    run (shift k st) cs = some (shift k st')
  | [], st, st', h => by
    simp only [run_nil, Option.some.injEq] at h
    subst h
    rfl
  | c :: cs, st, st', h => by
    rw [run_cons] at h ⊢
    cases hs : step st c with
    | none => simp [hs] at h
    | some st₁ =>
      rw [hs, Option.bind_some] at h
      rw [step_shift k hs, Option.bind_some]
      exact run_shift k h

private theorem start_shift (d k : Nat) : start (d + k) = shift k (start d) := rfl

/-! ### The frames, closed -/

private theorem units_append : ∀ {t : List Char} {us : List Nat}, Units t us → ∀ {t' : List Char} {us' : List Nat},
    Units t' us' → Units (t ++ t') (us ++ us')
  | _, _, .nil, _, _, h => h
  | _, _, .plain h1 h2 h3 ht, _, _, h => by
    rw [List.append_assoc]
    exact .plain h1 h2 h3 (units_append ht h)
  | _, _, .escape he ht, _, _, h => .escape he (units_append ht h)
  | _, _, .unicode hu ht, _, _, h => .unicode hu (units_append ht h)

private theorem items_snoc : ∀ {es : List Char} {xs : List Tree}, Items es xs →
    ∀ {b c vt : List Char} {x : Tree}, Ws b → Ws c → Node vt x → Items (es ++ b ++ ',' :: c ++ vt) (xs ++ [x])
  | _, _, .last hx, _, _, _, _, hb, hc, hv => .cons hx hb hc (.last hv)
  | _, _, .cons hx ha hb' hr, _, _, _, _, hb, hc, hv => by
    have := Items.cons hx ha hb' (items_snoc hr hb hc hv)
    simpa [List.append_assoc] using this

private theorem fields_snoc : ∀ {mt : List Char} {fs : List (List Nat × Tree)}, Fields mt fs →
    ∀ {c d k a b vt : List Char} {us : List Nat} {x : Tree}, Ws c → Ws d → Quoted k us → Ws a → Ws b → Node vt x →
      Fields (mt ++ c ++ ',' :: d ++ k ++ a ++ ':' :: b ++ vt) (fs ++ [(us, x)])
  | _, _, .last hk' ha' hb' hv', _, _, _, _, _, _, _, _, hc, hd, hk, ha, hb, hv => by
    have := Fields.cons hk' ha' hb' hv' hc hd (.last hk ha hb hv)
    simpa [List.append_assoc] using this
  | _, _, .cons hk' ha' hb' hv' hc' hd' hr, _, _, _, _, _, _, _, _, hc, hd, hk, ha, hb, hv => by
    have := Fields.cons hk' ha' hb' hv' hc' hd' (fields_snoc hr hc hd hk ha hb hv)
    simpa [List.append_assoc] using this

private theorem pairedItems_snoc : ∀ {xs : List Tree}, PairedItems xs → ∀ {x : Tree}, Paired x →
    PairedItems (xs ++ [x])
  | _, .nil, _, hx => .cons hx .nil
  | _, .cons hy hys, _, hx => .cons hy (pairedItems_snoc hys hx)

private theorem pairedFields_snoc : ∀ {fs : List (List Nat × Tree)}, PairedFields fs → ∀ {us : List Nat} {x : Tree},
    (decodeUtf16 us).isSome → Paired x → PairedFields (fs ++ [(us, x)])
  | _, .nil, _, _, hu, hx => .cons hu hx .nil
  | _, .cons hu' hy hys, _, _, hu, hx => .cons hu' hy (pairedFields_snoc hys hu hx)

private theorem itemPos_node {items : List Value} {t : List Char} (h : ItemPos items t) {inner : List Char} {x : Tree}
    (hx : Node inner x) : ∃ y, Node (t ++ inner ++ [']']) y ∧ (Paired x → Paired y) := by
  rcases h with ⟨-, a, rfl, ha⟩ | ⟨a, es, b, c, rfl, ha, he, hb, hc⟩
  · exact ⟨.array [x], by simpa using Node.array ha (Items.last hx) gap_nil, fun h => .array (.cons h .nil)⟩
  · obtain ⟨xs, hi, hf⟩ := items_of_elements he
    exact ⟨.array (xs ++ [x]), by simpa using Node.array ha (items_snoc hi hb hc hx) gap_nil,
      fun h => .array (pairedItems_snoc hf.paired h)⟩

private theorem keyPos_node {ms : List (String × Value)} {t₀ : List Char} (h : KeyPos ms t₀) {k : List Char}
    {us : List Nat} (hq : Quoted k us) {b c : List Char} (hb : Ws b) (hc : Ws c) {inner : List Char} {x : Tree}
    (hx : Node inner x) :
    ∃ y, Node (t₀ ++ k ++ b ++ ':' :: c ++ inner ++ ['}']) y ∧ ((decodeUtf16 us).isSome → Paired x → Paired y) := by
  rcases h with ⟨-, a, rfl, ha⟩ | ⟨a, mt, b', c', rfl, ha, hm, hb', hc'⟩
  · exact ⟨.object [(us, x)], by simpa using Node.object ha (Fields.last hq hb hc hx) gap_nil,
      fun hu h => .object (.cons hu h .nil)⟩
  · obtain ⟨fs, hfs, hff⟩ := fields_of_pairs hm
    exact ⟨.object (fs ++ [(us, x)]), by simpa using Node.object ha (fields_snoc hfs hb' hc' hq hb hc hx) gap_nil,
      fun hu h => .object (pairedFields_snoc hff.paired hu h)⟩

/-- After the characters `pre` that open the frames `fs`, a value, and each frame's closer, the innermost first, make a
JSON text; its strings pair if the value's do, as the items and members before it hold values. -/
private theorem outer_plain {B : Nat} {r : Option Value} : ∀ {fs : List Frame} {pre : List Char}, Outer B fs r pre →
    ∀ {inner : List Char} {x : Tree}, Node inner x →
      ∃ t, Plain (pre ++ inner ++ fs.map closer) t ∧ (Paired x → Paired t) := by
  intro fs
  induction fs with
  | nil =>
    intro pre h inner x hx
    exact ⟨x, ⟨pre, inner, [], by simp, h.2, hx, gap_nil⟩, id⟩
  | cons f fs ih =>
    intro pre h inner x hx
    cases f with
    | array items =>
      obtain ⟨t₁, t₂, rfl, ho, -, hpos⟩ := h
      obtain ⟨y, hy, hp⟩ := itemPos_node hpos hx
      obtain ⟨t, ht, hpt⟩ := ih ho hy
      exact ⟨t, by simpa [closer] using ht, hpt ∘ hp⟩
    | table ms keys key =>
      obtain ⟨t₁, t₂, rfl, ho, -, -, -, t₀, c, rfl, ⟨t₀', k, b, rfl, hkp, hks, hb⟩, hc⟩ := h
      obtain ⟨us, held, hq, hd, -⟩ := quoted_of_str hks
      obtain ⟨y, hy, hp⟩ := keyPos_node hkp hq hb hc hx
      obtain ⟨t, ht, hpt⟩ := ih ho hy
      exact ⟨t, by simpa [closer] using ht, fun h => hpt (hp (by simp [hd]) h)⟩

/-! ### The string, closed -/

private theorem cons_mid {c : Char} {rest₀ mid : List Char} (hc : c :: rest₀ = mid ++ ['"']) (x : List Char) :
    c :: (rest₀ ++ x) = mid ++ '"' :: x := by
  rw [← List.cons_append, hc, List.append_assoc]
  rfl

/-- In a string, the characters read, then what the string's text `tok` goes on with to units `us` and its closing
quote, then `:null` and the object's closer if it is a name, then the closers of the frames, make a JSON text; its
strings pair if `us` decodes. -/
private theorem string_plain {cs : List Char} {st : State} {key : Bool} {held : String} {e : Escape}
    (h : Inv cs st) (hm : st.mode = .string key held e) :
    ∃ tok, StrPre tok held e ∧ ∀ {c : Char} {mid rest₀ : List Char} {us : List Nat}, Units (tok ++ mid) us →
      c :: rest₀ = mid ++ ['"'] → ∃ rest t, Plain (cs ++ c :: rest) t ∧ ((decodeUtf16 us).isSome → Paired t) := by
  rcases st with ⟨b, fs, r, m⟩
  simp only at hm
  subst hm
  cases key with
  | false =>
    obtain ⟨pre, tok, rfl, ho, hp⟩ := h
    refine ⟨tok, hp, fun {c mid rest₀ us} hu hc => ?_⟩
    obtain ⟨t, ht, hpt⟩ := outer_plain ho (Node.string ⟨tok ++ mid, rfl, hu⟩)
    refine ⟨rest₀ ++ fs.map closer, t, ?_, fun hd => hpt (.string hd)⟩
    have e : pre ++ '"' :: tok ++ c :: (rest₀ ++ fs.map closer) =
        pre ++ ('"' :: (tok ++ mid) ++ ['"']) ++ fs.map closer := by
      rw [cons_mid hc]
      simp
    rw [e]
    exact ht
  | true =>
    match fs, h with
    | .table ms keys pk :: fs', ⟨pre, t₀, tok, hcs, ho, _, _, hkp, hp⟩ =>
      subst hcs
      refine ⟨tok, hp, fun {c mid rest₀ us} hu hc => ?_⟩
      obtain ⟨y, hy, hpy⟩ := keyPos_node hkp ⟨tok ++ mid, rfl, hu⟩ gap_nil gap_nil Node.null
      obtain ⟨t, ht, hpt⟩ := outer_plain ho hy
      refine ⟨rest₀ ++ ':' :: ['n', 'u', 'l', 'l'] ++ '}' :: fs'.map closer, t, ?_, fun hd => hpt (hpy hd .null)⟩
      have e : pre ++ t₀ ++ '"' :: tok ++ c :: (rest₀ ++ ':' :: ['n', 'u', 'l', 'l'] ++ '}' :: fs'.map closer) =
          pre ++ (t₀ ++ ('"' :: (tok ++ mid) ++ ['"']) ++ [] ++ ':' :: [] ++ ['n', 'u', 'l', 'l'] ++ ['}']) ++
            fs'.map closer := by
        rw [List.append_assoc rest₀, cons_mid hc]
        simp
      rw [e]
      exact ht

private theorem hexOf_zeros {ds : List Char} {code : Nat} (h : hexOf ds = some code) :
    ∀ m, ∃ u, hexOf (ds ++ List.replicate m '0') = some u
  | 0 => ⟨code, by simpa using h⟩
  | m + 1 => by
    obtain ⟨u, hu⟩ := hexOf_zeros h m
    refine ⟨u * 16 + 0, ?_⟩
    rw [List.replicate_succ', ← List.append_assoc, hexOf_snoc, hu]
    rfl

private theorem hex_units {ds : List Char} {u : Nat} (h : hexOf ds = some u) (hl : ds.length = 4) {t : List Char}
    {us : List Nat} (ht : Units t us) : Units ('\\' :: 'u' :: ds ++ t) (u :: us) := by
  obtain ⟨a, b, c, d, rfl⟩ := four_of_length hl
  exact .unicode (hex4_of_hexOf h) ht

private theorem pad_units {ds : List Char} {code : Nat} (h : hexOf ds = some code) (hl : ds.length < 4) {c : Char}
    {x : Nat} (hc : hexValue? c = some x) {t : List Char} {us : List Nat} (ht : Units t us) :
    ∃ u, Units ('\\' :: 'u' :: (ds ++ c :: List.replicate (3 - ds.length) '0') ++ t) (u :: us) := by
  have h1 : hexOf (ds ++ [c]) = some (code * 16 + x) := by simp [hexOf_snoc, h, hc]
  obtain ⟨u, hu⟩ := hexOf_zeros h1 (3 - ds.length)
  refine ⟨u, ?_⟩
  have := hex_units hu (by simp; omega) ht
  simpa using this

/-- In a string's text, after an escape's backslash, `u` and fewer than four hex digits, a hex digit `c` goes on to
units, the escape's other digits zeros. -/
private theorem unicode_mid {tok : List Char} {held : String} {n code : Nat} (hp : StrPre tok held (.unicode n code))
    {c : Char} {x : Nat} (hc : hexValue? c = some x) :
    ∃ mid us rest₀, Units (tok ++ mid) us ∧ c :: rest₀ = mid ++ ['"'] := by
  obtain ⟨t, ds, rfl, ht, hds, hlen, hn, -⟩ := hp
  obtain ⟨us₀, hu₀, -⟩ := units_of_chars ht
  obtain ⟨u, hu⟩ := pad_units hds (by omega) hc Units.nil
  refine ⟨c :: List.replicate (3 - ds.length) '0', us₀ ++ [u], List.replicate (3 - ds.length) '0' ++ ['"'], ?_,
    by simp⟩
  have := units_append hu₀ hu
  simpa using this

/-- After a high surrogate's escape, a character of a string goes on to units, or `"` closes it. -/
private theorem high_mid {tok : List Char} {held : String} {h : Nat} (hp : StrPre tok held (.high h)) {c : Char}
    (h20 : 0x20 ≤ c.toNat) (hb : c ≠ '\\') : ∃ mid us rest₀, Units (tok ++ mid) us ∧ c :: rest₀ = mid ++ ['"'] := by
  obtain ⟨t, ds, rfl, ht, hds, hlen, -⟩ := hp
  obtain ⟨us₀, hu₀, -⟩ := units_of_chars ht
  by_cases hq : c = '"'
  · subst hq
    refine ⟨[], us₀ ++ [h], [], ?_, rfl⟩
    have := units_append hu₀ (hex_units hds hlen Units.nil)
    simpa using this
  · refine ⟨[c], us₀ ++ (h :: (utf16 c ++ [])), ['"'], ?_, rfl⟩
    have := units_append hu₀ (hex_units hds hlen (Units.plain h20 hq hb Units.nil))
    simpa using this

/-- After a high surrogate's escape and a backslash, an escape's character goes on to units. -/
private theorem highBackslash_mid {tok : List Char} {held : String} {h : Nat}
    (hp : StrPre tok held (.highBackslash h)) {c d : Char} (hd : unescape? c = some d) :
    ∃ mid us rest₀, Units (tok ++ mid) us ∧ c :: rest₀ = mid ++ ['"'] := by
  obtain ⟨t, ds, rfl, ht, hds, hlen, -⟩ := hp
  obtain ⟨us₀, hu₀, -⟩ := units_of_chars ht
  refine ⟨[c], us₀ ++ [h, d.toNat], ['"'], ?_, rfl⟩
  have := units_append hu₀ (hex_units hds hlen (Units.escape hd Units.nil))
  simpa using this

/-- After a high surrogate's escape, a backslash, `u` and fewer than four hex digits, a hex digit `c` goes on to
units, the escape's other digits zeros. -/
private theorem low_mid {tok : List Char} {held : String} {h n code : Nat} (hp : StrPre tok held (.low h n code))
    {c : Char} {x : Nat} (hc : hexValue? c = some x) :
    ∃ mid us rest₀, Units (tok ++ mid) us ∧ c :: rest₀ = mid ++ ['"'] := by
  obtain ⟨t, ds, ds', rfl, ht, hds, hlen, -, -, hds', hlen', hn, -⟩ := hp
  obtain ⟨us₀, hu₀, -⟩ := units_of_chars ht
  obtain ⟨u, hu⟩ := pad_units hds' (by omega) hc Units.nil
  refine ⟨c :: List.replicate (3 - ds'.length) '0', us₀ ++ [h, u], List.replicate (3 - ds'.length) '0' ++ ['"'], ?_,
    by simp⟩
  have := units_append hu₀ (hex_units hds hlen hu)
  simpa using this

/-! ### The refusals -/

/-- A character that the scanner refuses for the bound, which it names, begins a JSON text of a value after the
characters before it. -/
theorem refusal_depth {d : Nat} {cs : List Char} {st : State} {c : Char} {k : Nat} (hr : run (start d) cs = some st)
    (hs : step st c = none) (hw : refusal st c = .depth k) : k = d ∧ ∃ rest v, Text (cs ++ c :: rest) v := by
  rcases st with ⟨b, fs, r, m⟩
  have hb := run_bound hr
  cases m with
  | value =>
    simp only [refusal] at hw
    split at hw
    · rename_i hc
      obtain ⟨hc, rfl⟩ := hc
      cases hw
      refine ⟨by simpa [Bound, start] using hb, ?_⟩
      have h1 := run_shift 1 hr
      rw [← start_shift] at h1
      have h2 : (run (start (d + 1)) (cs ++ [c])).isSome := by
        rw [run_append, h1, Option.bind_some, run_cons]
        rcases hc with rfl | rfl <;> simp [step, stepValue, startValue, openFrame]
      obtain ⟨rest, v, hv, -⟩ := (alive_run (d + 1) (cs ++ [c])).mp h2
      exact ⟨rest, v, Rfc8259.text_iff_strict.mpr (by simpa using hv)⟩
    · cases hw
  | string key held e =>
    cases e <;> simp only [refusal] at hw <;> first | cases hw | (split at hw <;> cases hw)
  | _ => cases hw

/-- A character that the scanner refuses as ending a name that its table has begins a JSON text whose strings pair
after the characters before it, but no JSON text of a value. -/
theorem refusal_name {d : Nat} {cs : List Char} {st : State} {c : Char} (hr : run (start d) cs = some st)
    (hs : step st c = none) (hw : refusal st c = .name) :
    (∃ rest t, Plain (cs ++ c :: rest) t ∧ Paired t) ∧ ¬ ∃ rest v, Text (cs ++ c :: rest) v := by
  have hinv : Inv cs st := by simpa using run_inv (inv_start d) hr
  obtain ⟨held, hm, rfl⟩ : ∃ held, st.mode = .string true held .none ∧ c = '"' := by
    rcases st with ⟨b, fs, r, m⟩
    cases m with
    | string key held e =>
      cases e with
      | none =>
        simp only [refusal] at hw
        split at hw
        · rename_i h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨held, rfl, rfl⟩
        · cases hw
      | _ => simp only [refusal] at hw <;> first | cases hw | (split at hw <;> cases hw)
    | value => simp only [refusal] at hw; split at hw <;> cases hw
    | _ => cases hw
  constructor
  · obtain ⟨tok, hp, hcont⟩ := string_plain hinv hm
    obtain ⟨us, hu, hd⟩ := units_of_chars hp
    obtain ⟨rest, t, ht, hpt⟩ := hcont (mid := []) (rest₀ := []) (by simpa using hu) rfl
    exact ⟨rest, t, ht, hpt (by simp [hd])⟩
  · rintro ⟨rest, v, hv⟩
    have := text_run (Rfc8259.text_iff_strict.mp hv) (d := d + v.depth) (by omega)
    rw [start_shift, run_append, run_shift v.depth hr, Option.bind_some, run_cons,
      step_shift_eq v.depth (by simp [hm]) _, hs] at this
    simp at this

/-- A character that the scanner refuses as leaving a surrogate unpaired begins a JSON text after the characters
before it. -/
theorem refusal_surrogate {d : Nat} {cs : List Char} {st : State} {c : Char} (hr : run (start d) cs = some st)
    (hs : step st c = none) (hw : refusal st c = .surrogate) : ∃ rest t, Plain (cs ++ c :: rest) t := by
  have hinv : Inv cs st := by simpa using run_inv (inv_start d) hr
  rcases st with ⟨b, fs, r, m⟩
  cases m with
  | string key held e =>
    obtain ⟨tok, hp, hcont⟩ := string_plain hinv rfl
    have hmid : ∃ mid us rest₀, Units (tok ++ mid) us ∧ c :: rest₀ = mid ++ ['"'] := by
      cases e with
      | none => simp only [refusal] at hw; split at hw <;> cases hw
      | backslash => cases hw
      | unicode n code =>
        simp only [refusal] at hw
        split at hw
        · rename_i hc
          cases hx : hexValue? c with
          | none => simp [hx] at hc
          | some x => exact unicode_mid hp hx
        · cases hw
      | high h =>
        simp only [refusal] at hw
        split at hw
        · rename_i hc
          have hne : c ≠ '\\' := by
            rintro rfl
            simp [step, stepString, strStep, strChar] at hs
          exact high_mid hp hc hne
        · cases hw
      | highBackslash h =>
        simp only [refusal] at hw
        split at hw
        · rename_i hc
          obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp hc
          exact highBackslash_mid hp hd'
        · cases hw
      | low h n code =>
        simp only [refusal] at hw
        split at hw
        · rename_i hc
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hc
          exact low_mid hp hx
        · cases hw
    obtain ⟨mid, us, rest₀, hu, hc⟩ := hmid
    obtain ⟨rest, t, ht, -⟩ := hcont hu hc
    exact ⟨rest, t, ht⟩
  | value => simp only [refusal] at hw; split at hw <;> cases hw
  | _ => cases hw

/-- When the scanner refuses the characters past ASCII as leaving a surrogate unpaired, each begins a JSON text after
the characters before it. -/
theorem refusalRange_surrogate {d : Nat} {cs : List Char} {st : State} (hr : run (start d) cs = some st)
    (hw : refusalRange st = .surrogate) {c : Char} (h80 : 0x80 ≤ c.toNat) : ∃ rest t, Plain (cs ++ c :: rest) t := by
  have hinv : Inv cs st := by simpa using run_inv (inv_start d) hr
  obtain ⟨key, held, h, hm⟩ : ∃ key held h, st.mode = .string key held (.high h) := by
    simp only [refusalRange] at hw
    split at hw
    · rename_i key held h hm
      exact ⟨key, held, h, hm⟩
    · cases hw
  obtain ⟨tok, hp, hcont⟩ := string_plain hinv hm
  obtain ⟨mid, us, rest₀, hu, hc⟩ := high_mid hp (by omega) (ne_wide h80 (by decide))
  obtain ⟨rest, t, ht, -⟩ := hcont hu hc
  exact ⟨rest, t, ht⟩

end Scan

end ExactJSON
