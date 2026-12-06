module

public import ExactJSON.Codec
public import ExactJSON.Nest
public meta import Lean.Elab.Deriving.Util

@[expose] public section

namespace ExactJSON.Derive

universe u

def present : List (String × Bool) → List (Option Value) → List (String × Value)
  | (k, _) :: schema, some v :: es => (k, v) :: present schema es
  | _ :: schema, none :: es => present schema es
  | _, _ => []

def record (schema : List (String × Bool)) (es : List (Option Value)) : Value := .table ⟨present schema es⟩

def slots (name : String) : List (String × Bool) → List (String × Value) → Except String (List (Option Value))
  | [], [] => .ok []
  | [], (k, _) :: _ => .error s!"{name} has no field {pushString "" k}"
  | (key, optional) :: schema, (k, v) :: rest =>
    if k == key then (some v :: ·) <$> slots name schema rest
    else if optional then (none :: ·) <$> slots name schema ((k, v) :: rest)
    else if k < key then .error s!"{name} has no field {pushString "" k}"
    else .error s!"missing key {pushString "" key}"
  | (key, optional) :: schema, [] =>
    if optional then (none :: ·) <$> slots name schema [] else .error s!"missing key {pushString "" key}"

def only (keys : List String) : Value → Value
  | .table ⟨ms⟩ => .table ⟨ms.filter fun m => keys.contains m.1⟩
  | v => v

def fields (name : String) (schema : List (String × Bool)) (v : Value) : Except String (List (Option Value)) :=
  match only (schema.map (·.1)) v with
  | .table ⟨ms⟩ => slots name schema ms
  | v => typeMismatch s!"a table ({name})" v

def req {α : Type u} (read : Value → Except String α) (key : String) : Option Value → Except String α
  | some v => withContext key (read v)
  | none => .error s!"missing key {key}"

def opt {α : Type u} (read : Value → Except String α) (key : String) : Option Value → Except String (Option α)
  | some v => some <$> withContext key (read v)
  | none => .ok none

def ofTag : String × Option Value → Value
  | (name, none) => .string name
  | (name, some p) => .table #[(name, p)]

def tag? : Value → Except String (String × Option Value)
  | .string s => .ok (s, none)
  | .table #[(k, p)] => .ok (k, some p)
  | v => typeMismatch "a constructor: its name, or a table of one key" v

def codesLt : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | a :: as, b :: bs => if Nat.blt a b then true else if Nat.beq a b then codesLt as bs else false
  | _, _ => false

theorem lt_of_codesLt : ∀ {l₁ l₂ : List Char}, codesLt (l₁.map Char.toNat) (l₂.map Char.toNat) = true → l₁ < l₂
  | [], _ :: _, _ => List.Lex.nil
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, codesLt] at h
    by_cases hab : Nat.blt a.toNat b.toNat = true
    · exact List.Lex.rel (by simpa [Nat.blt_eq, Char.lt_def, UInt32.lt_iff_toNat_lt] using hab)
    · simp only [hab, Bool.false_eq_true, ite_false] at h
      by_cases he : Nat.beq a.toNat b.toNat = true
      · simp only [he, ite_true] at h
        have : a = b := Char.ext (UInt32.toNat_inj.mp (by simpa using he))
        subst this
        exact List.Lex.cons (lt_of_codesLt h)
      · simp [he] at h
  | [], [], h => by simp [codesLt] at h
  | _ :: _, [], h => by simp [codesLt] at h

theorem string_lt {l₁ l₂ : List Char} (h : codesLt (l₁.map Char.toNat) (l₂.map Char.toNat) = true) :
    String.ofList l₁ < String.ofList l₂ :=
  String.toList_lt_toList_iff.mp (by rw [String.toList_ofList, String.toList_ofList]; exact lt_of_codesLt h)

theorem keysIncreaseFrom_nil {a : String} : keysIncreaseFrom a [] = true := rfl

theorem keysIncreaseFrom_cons {a b : String} {rest : List String} (h : a < b) (t : keysIncreaseFrom b rest = true) :
    keysIncreaseFrom a (b :: rest) = true := by
  simp only [keysIncreaseFrom, decide_eq_true h, t, Bool.and_self]

theorem keysIncrease_nil : keysIncrease [] = true := rfl

theorem keysIncrease_cons {a : String} {rest : List String} (h : keysIncreaseFrom a rest = true) :
    keysIncrease (a :: rest) = true := h

inductive Fits : List (String × Bool) → List (Option Value) → Prop
  | nil : Fits [] []
  | req {k : String} {v : Value} {s es} : Fits s es → Fits ((k, false) :: s) (some v :: es)
  | opt {k : String} {o : Option Value} {s es} : Fits s es → Fits ((k, true) :: s) (o :: es)

def Above (key : String) (schema : List (String × Bool)) : Prop := ∀ p ∈ schema, key < p.1

theorem above_of_increase {key : String} {schema : List (String × Bool)}
    (h : keysIncreaseFrom key (schema.map (·.1)) = true) : Above key schema := by
  induction schema generalizing key with
  | nil => intro p hp; cases hp
  | cons q rest ih =>
    simp only [List.map, keysIncreaseFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact Std.lt_trans h.1 (ih h.2 p hp)

theorem present_above {key : String} {schema es} (h : Above key schema) : ∀ p ∈ present schema es, key < p.1 := by
  induction schema generalizing es with
  | nil => cases es <;> simp [present]
  | cons q rest ih =>
    obtain ⟨k, b⟩ := q
    have hk : key < k := h (k, b) (List.mem_cons_self ..)
    have hr : Above key rest := fun p hp => h p (List.mem_cons_of_mem _ hp)
    cases es with
    | nil => simp [present]
    | cons e es =>
      cases e with
      | none => exact ih hr
      | some v =>
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hk
        · exact ih hr p hp

theorem slots_present_none {name : String} {key : String} {schema : List (String × Bool)} {es}
    (hrest : ∀ p ∈ present schema es, key < p.1) (ih : slots name schema (present schema es) = .ok es) :
    slots name ((key, true) :: schema) (present schema es) = .ok (none :: es) := by
  generalize hl : present schema es = l at hrest ih
  cases l with
  | nil => simp [slots, ih, Functor.map, Except.map]
  | cons p rest =>
    obtain ⟨k, v⟩ := p
    have hk : key < k := hrest (k, v) (List.mem_cons_self ..)
    have hne : (k == key) = false := by
      rw [beq_eq_false_iff_ne]; intro h; subst h; exact Std.lt_irrefl hk
    simp [slots, hne, ih, Functor.map, Except.map]

theorem slots_present {name : String} {schema : List (String × Bool)} {es : List (Option Value)}
    (hsorted : keysIncrease (schema.map (·.1)) = true) (hfit : Fits schema es) :
    slots name schema (present schema es) = .ok es := by
  induction hfit with
  | nil => rfl
  | @req k v s es _ ih =>
    have hs : keysIncrease (s.map (·.1)) = true := by
      cases s with
      | nil => rfl
      | cons q rest => simp only [List.map, keysIncrease, keysIncreaseFrom, Bool.and_eq_true] at hsorted ⊢; exact hsorted.2
    simp [present, slots, ih hs, Functor.map, Except.map]
  | @opt k o s es _ ih =>
    have hs : keysIncrease (s.map (·.1)) = true := by
      cases s with
      | nil => rfl
      | cons q rest => simp only [List.map, keysIncrease, keysIncreaseFrom, Bool.and_eq_true] at hsorted ⊢; exact hsorted.2
    have habove : Above k s := above_of_increase (by simpa [keysIncrease] using hsorted)
    cases o with
    | none => exact slots_present_none (present_above habove) (ih hs)
    | some v => simp [present, slots, ih hs, Functor.map, Except.map]

theorem map_ok {α β : Type u} {f : α → β} {x : Except String α} {b : β} (h : f <$> x = .ok b) :
    ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

private theorem slots_ok {name : String} : ∀ {schema : List (String × Bool)} {ms : List (String × Value)}
    {es : List (Option Value)}, slots name schema ms = .ok es → ms = present schema es ∧ es.length = schema.length
  | [], [], _, h => by cases h; exact ⟨rfl, rfl⟩
  | [], (_, _) :: _, _, h => by cases h
  | (key, optional) :: schema, (k, v) :: rest, _, h => by
    unfold slots at h
    by_cases hk : (k == key) = true
    · rw [ite_eq_left hk] at h
      obtain ⟨es, hs, rfl⟩ := map_ok h
      obtain ⟨hms, hlen⟩ := slots_ok hs
      rw [beq_iff_eq.mp hk, hms]
      exact ⟨rfl, congrArg (· + 1) hlen⟩
    · rw [ite_eq_right hk] at h
      cases optional with
      | true =>
        rw [ite_eq_left rfl] at h
        obtain ⟨es, hs, rfl⟩ := map_ok h
        obtain ⟨hms, hlen⟩ := slots_ok hs
        exact ⟨hms, congrArg (· + 1) hlen⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at h
        split at h <;> cases h
  | (_, optional) :: schema, [], _, h => by
    unfold slots at h
    cases optional with
    | true =>
      rw [ite_eq_left rfl] at h
      obtain ⟨es, hs, rfl⟩ := map_ok h
      obtain ⟨hms, hlen⟩ := slots_ok hs
      exact ⟨hms, congrArg (· + 1) hlen⟩
    | false => cases h

private theorem fields_ok {name : String} {schema : List (String × Bool)} {v : Value} {es : List (Option Value)}
    (h : fields name schema v = .ok es) :
    ∃ ms, only (schema.map (·.1)) v = .table ⟨ms⟩ ∧ ms = present schema es ∧ es.length = schema.length := by
  unfold fields at h
  split at h
  · rename_i ms hms
    obtain ⟨h1, h2⟩ := slots_ok h
    exact ⟨ms, hms, h1, h2⟩
  · cases h

theorem req_some {α : Type u} {read : Value → Except String α} {key : String} {v : Value} {a : α}
    (h : read v = .ok a) : req read key (some v) = .ok a := by
  simp [req, h, withContext, Except.mapError]

theorem opt_map {α : Type u} [ToValue α] {read : Value → Except String α} {key : String}
    (h : ∀ a : α, read (toValue a) = .ok a) (o : Option α) : opt read key (o.map toValue) = .ok o := by
  cases o <;> simp [opt, h, withContext, Except.mapError, Functor.map, Except.map]

theorem opt_map_of {α : Type u} {read : Value → Except String α} {enc : α → Value} {key : String} {o : Option α}
    (h : ∀ a, o = some a → read (enc a) = .ok a) : opt read key (o.map enc) = .ok o := by
  cases o with
  | none => rfl
  | some a => simp [opt, h a rfl, withContext, Except.mapError, Functor.map, Except.map]

theorem withContext_ok {α : Type u} {context : String} {x : Except String α} {a : α}
    (h : withContext context x = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => exact h

theorem req_ok {α : Type u} {read : Value → Except String α} {key : String} {e : Option Value} {a : α}
    (h : req read key e = .ok a) : ∃ v, e = some v ∧ read v = .ok a := by
  cases e with
  | none => cases h
  | some v => exact ⟨v, rfl, withContext_ok h⟩

theorem req_view {α : Type u} {read : Value → Except String α} {f : Value → Value} {enc : α → Value} {key : String}
    {e : Option Value} {a : α} (h : req read key e = .ok a) (hl : Lawful read f enc) : e.map f = some (enc a) := by
  obtain ⟨v, rfl, hv⟩ := req_ok h
  exact congrArg some ((hl a v).mp hv)

theorem opt_view {α : Type u} {read : Value → Except String α} {f : Value → Value} {enc : α → Value} {key : String}
    {e : Option Value} {o : Option α} (h : opt read key e = .ok o) (hl : Lawful read f enc) : e.map f = o.map enc := by
  cases e with
  | none => cases h; rfl
  | some v =>
    obtain ⟨a, ha, rfl⟩ := map_ok h
    exact congrArg some ((hl a v).mp (withContext_ok ha))

theorem req_see {α : Type u} {read : Value → Except String α} {f : Value → Value} {enc : α → Value} {key : String}
    {e : Option Value} {a : α} (h : e.map f = some (enc a)) (hl : Lawful read f enc) : req read key e = .ok a := by
  cases e with
  | none => cases h
  | some v => exact req_some ((hl a v).mpr (Option.some.inj h))

theorem opt_see {α : Type u} {read : Value → Except String α} {f : Value → Value} {enc : α → Value} {key : String}
    {e : Option Value} {o : Option α} (h : e.map f = o.map enc) (hl : Lawful read f enc) : opt read key e = .ok o := by
  cases e with
  | none =>
    cases o with
    | none => rfl
    | some _ => cases h
  | some v =>
    cases o with
    | none => cases h
    | some a =>
      simp [opt, (hl a v).mpr (Option.some.inj h), withContext, Except.mapError, Functor.map, Except.map]

theorem tag?_ofTag (t : String × Option Value) : tag? (ofTag t) = .ok t := by
  obtain ⟨n, _ | p⟩ := t <;> rfl

private theorem tag?_ok {v : Value} {t : String × Option Value} (h : tag? v = .ok t) : v = ofTag t := by
  cases v with
  | string s => cases h; rfl
  | table ms =>
    obtain ⟨l⟩ := ms
    match l, h with
    | [], h => cases h
    | [(_, _)], h => cases h; rfl
    | _ :: _ :: _, h => cases h
  | _ => cases h

def fuel {α : Type u} (step : (Value → Except String α) → Value → Except String α) :
    Nat → Value → Except String α
  | 0, _ => .error "decoding recursed deeper than the value"
  | n + 1, v => step (fuel step n) v

def fix {α : Type u} (step : (Value → Except String α) → Value → Except String α) (v : Value) :
    Except String α :=
  fuel step (Value.depth v + 1) v

theorem fuel_ok {α : Type u} (step : (Value → Except String α) → Value → Except String α)
    (enc : α → Value)
    (hstep : ∀ (decode : Value → Except String α) (a : α),
      (∀ b, Value.depth (enc b) < Value.depth (enc a) → decode (enc b) = .ok b) → step decode (enc a) = .ok a) :
    ∀ n a, Value.depth (enc a) < n → fuel step n (enc a) = .ok a := by
  intro n
  induction n with
  | zero => intro a h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih => exact fun a h => hstep _ a fun b hb => ih b (by omega)

theorem fix_ok {α : Type u} (step : (Value → Except String α) → Value → Except String α)
    (enc : α → Value)
    (hstep : ∀ (decode : Value → Except String α) (a : α),
      (∀ b, Value.depth (enc b) < Value.depth (enc a) → decode (enc b) = .ok b) → step decode (enc a) = .ok a)
    (a : α) : fix step (enc a) = .ok a :=
  fuel_ok step enc hstep _ a (Nat.lt_succ_self _)

def fuelView (step : (Value → Value) → Value → Value) : Nat → Value → Value
  | 0, .null => .null
  | 0, _ => .boolean true
  | n + 1, v => step (fuelView step n) v

def fixView (step : (Value → Value) → Value → Value) (v : Value) : Value :=
  fuelView step (Value.depth v + 1) v

private theorem fuelView_zero_keeps (step : (Value → Value) → Value → Value) : Keeps (fuelView step 0) := by
  intro w
  cases w <;> first | exact Iff.rfl | exact ⟨nofun, nofun⟩

theorem fix_iff {α : Type u} (step : (Value → Except String α) → Value → Except String α)
    (vstep : (Value → Value) → Value → Value) (enc : α → Value) (hnull : ∀ a, enc a ≠ .null)
    (hbool : ∀ a, enc a ≠ .boolean true)
    (hstep : ∀ decode view, Lawful decode view enc → Keeps view → Lawful (step decode) (vstep view) enc)
    (hkeep : ∀ view, Keeps (vstep view)) :
    Lawful (fix step) (fixView vstep) enc := by
  have key : ∀ n, Lawful (fuel step n) (fuelView vstep n) enc ∧ Keeps (fuelView vstep n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun a w => ⟨fun h => (by cases h), fun h => ?_⟩, fuelView_zero_keeps vstep⟩
      cases w with
      | null => exact absurd h.symm (hnull a)
      | _ => exact absurd h.symm (hbool a)
    | succ n ih => exact ⟨hstep _ _ ih.1 ih.2, hkeep _⟩
  exact fun a w => (key (Value.depth w + 1)).1 a w

theorem depth_le_items {v : Value} : ∀ {xs : List Value}, v ∈ xs → Value.depth v ≤ itemsDepth xs
  | _ :: _, .head _ => by simp only [itemsDepth]; omega
  | _ :: _, .tail _ h => by have := depth_le_items h; simp only [itemsDepth]; omega

theorem depth_le_members {v : Value} : ∀ {ms : List (String × Value)} {k : String}, (k, v) ∈ ms → Value.depth v ≤ membersDepth ms
  | _ :: _, _, .head _ => by simp only [membersDepth]; omega
  | (_, _) :: _, _, .tail _ h => by have := depth_le_members h; simp only [membersDepth]; omega

theorem mem_present {v : Value} : ∀ {schema : List (String × Bool)} {es : List (Option Value)},
    Fits schema es → some v ∈ es → ∃ k, (k, v) ∈ present schema es
  | _, _, .nil, h => by cases h
  | _, _, @Fits.req k w s es hf, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨k, List.mem_cons_self ..⟩
    · obtain ⟨k', hk⟩ := mem_present hf h; exact ⟨k', List.mem_cons_of_mem _ hk⟩
  | _, _, @Fits.opt k o s es hf, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; exact ⟨k, List.mem_cons_self ..⟩
    · obtain ⟨k', hk⟩ := mem_present hf h
      cases o with
      | none => exact ⟨k', hk⟩
      | some w => exact ⟨k', List.mem_cons_of_mem _ hk⟩

theorem depth_ofTag_record {n : String} {schema : List (String × Bool)} {es : List (Option Value)} {v : Value}
    (hfit : Fits schema es) (hmem : some v ∈ es) : Value.depth v < Value.depth (ofTag (n, some (record schema es))) := by
  obtain ⟨k, hk⟩ := mem_present hfit hmem
  have := depth_le_members hk
  simp only [ofTag, record, Value.depth, membersDepth, List.toArray]
  omega

theorem depth_record {schema : List (String × Bool)} {es : List (Option Value)} {v : Value}
    (hfit : Fits schema es) (hmem : some v ∈ es) : Value.depth v < Value.depth (record schema es) := by
  obtain ⟨k, hk⟩ := mem_present hfit hmem
  have := depth_le_members hk
  simp only [record, Value.depth]
  omega

theorem mem_of_map_some {α : Type u} {es : List (Option Value)} {o : Option α} {f : α → Value} {b : α}
    (hb : o = some b) (h : o.map f ∈ es) : some (f b) ∈ es := by
  subst hb
  exact h

theorem depth_ofTag_array {n : String} {xs : List Value} {v : Value} (hmem : v ∈ xs) :
    Value.depth v < Value.depth (ofTag (n, some (.array ⟨xs⟩))) := by
  have := depth_le_items hmem
  simp only [ofTag, Value.depth, membersDepth]
  omega

theorem depth_ofTag_some {n : String} {v : Value} : Value.depth v < Value.depth (ofTag (n, some v)) := by
  simp only [ofTag, Value.depth, membersDepth]
  omega

inductive AllValid : List (Option Value) → Prop
  | nil : AllValid []
  | some {v : Value} {es} : v.Valid → AllValid es → AllValid (some v :: es)
  | none {es} : AllValid es → AllValid (none :: es)

theorem AllValid.map {α : Type u} [ToValue α] {es} (h : ∀ a : α, (toValue a).Valid) (o : Option α)
    (t : AllValid es) : AllValid (o.map toValue :: es) := by
  cases o with
  | none => exact .none t
  | some a => exact .some (h a) t

theorem AllValid.map_of {α : Type u} {enc : α → Value} {es} {o : Option α}
    (h : ∀ a, o = Option.some a → (enc a).Valid) (t : AllValid es) : AllValid (o.map enc :: es) := by
  cases o with
  | none => exact AllValid.none t
  | some a => exact AllValid.some (h a rfl) t

theorem present_keys_sublist : ∀ {schema : List (String × Bool)} {es : List (Option Value)},
    ((present schema es).map (·.1)).Sublist (schema.map (·.1))
  | [], _ => by simp [present]
  | (k, b) :: s, [] => by simp [present]
  | (k, b) :: s, some v :: es => by simpa [present] using present_keys_sublist (schema := s) (es := es)
  | (k, b) :: s, none :: es => by
    simpa [present] using (present_keys_sublist (schema := s) (es := es)).cons k

theorem membersValid_present : ∀ {schema : List (String × Bool)} {es : List (Option Value)},
    AllValid es → membersValid (present schema es) = true
  | [], _, _ => by simp [present, membersValid]
  | (k, b) :: s, [], _ => by simp [present, membersValid]
  | (k, b) :: s, some v :: es, .some hv t => by simp [present, membersValid, hv, membersValid_present (schema := s) t]
  | (k, b) :: s, none :: es, .none t => by simpa [present] using membersValid_present (schema := s) t

theorem valid_record {schema : List (String × Bool)} {es : List (Option Value)}
    (hsorted : keysIncrease (schema.map (·.1)) = true) (hv : AllValid es) : (record schema es).Valid := by
  have hp := ((keysIncrease_iff _).mp hsorted).sublist (present_keys_sublist (schema := schema) (es := es))
  simp only [Value.Valid, record, Value.isValid, Bool.and_eq_true]
  exact ⟨(keysIncrease_iff _).mpr hp, membersValid_present hv⟩

theorem valid_ofTag_none {n : String} : (ofTag (n, none)).Valid := rfl

theorem valid_ofTag_some {n : String} {v : Value} (h : v.Valid) : (ofTag (n, some v)).Valid := by
  simp only [Value.Valid, ofTag, Value.isValid, keysIncrease, keysIncreaseFrom, membersValid, h, Bool.and_true, List.map]

theorem valid_array {xs : List Value} (h : itemsValid xs = true) : (Value.array ⟨xs⟩).Valid := h

theorem itemsValid_cons {v : Value} {xs : List Value} (h : v.Valid) (t : itemsValid xs = true) :
    itemsValid (v :: xs) = true := by simp [itemsValid, h, t]

theorem record_ne_null {schema : List (String × Bool)} {es : List (Option Value)} : record schema es ≠ .null := nofun

theorem ofTag_ne_null (t : String × Option Value) : ofTag t ≠ .null := by
  obtain ⟨n, _ | p⟩ := t <;> nofun

theorem ofTag_ne_boolean (t : String × Option Value) : ofTag t ≠ .boolean true := by
  obtain ⟨n, _ | p⟩ := t <;> nofun

theorem record_ne_boolean {schema : List (String × Bool)} {es : List (Option Value)} :
    record schema es ≠ .boolean true := nofun

theorem valid_of_depth {α : Type u} (enc : α → Value)
    (h : ∀ a, (∀ b, Value.depth (enc b) < Value.depth (enc a) → (enc b).Valid) → (enc a).Valid) : ∀ a, (enc a).Valid := by
  suffices ∀ n a, Value.depth (enc a) < n → (enc a).Valid from fun a => this _ a (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro a h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih => exact fun a ha => h a fun b hb => ih b (by omega)

theorem present_keys_mem {schema : List (String × Bool)} {es : List (Option Value)} {m : String × Value}
    (h : m ∈ present schema es) : m.1 ∈ schema.map (·.1) :=
  (present_keys_sublist (schema := schema) (es := es)).subset (List.mem_map_of_mem h)

theorem only_record {schema : List (String × Bool)} {es : List (Option Value)} :
    only (schema.map (·.1)) (record schema es) = record schema es := by
  show Value.table ⟨(present schema es).filter _⟩ = _
  rw [List.filter_eq_self.mpr fun m hm => by simpa using present_keys_mem hm]
  rfl

theorem fields_record {name : String} {schema : List (String × Bool)} {es : List (Option Value)}
    (hsorted : keysIncrease (schema.map (·.1)) = true) (hfit : Fits schema es) :
    fields name schema (record schema es) = .ok es := by
  unfold fields
  rw [only_record]
  exact slots_present hsorted hfit

def see (views : List (String × (Value → Value))) (m : String × Value) : String × Value :=
  (m.1, match List.lookup m.1 views with
    | some f => f m.2
    | none => m.2)

def seeAll : List (String × (Value → Value)) → List (Option Value) → List (Option Value)
  | (_, f) :: vs, e :: es => e.map f :: seeAll vs es
  | [], es => es
  | _ :: _, [] => []

theorem seeAll_cons {k : String} {f : Value → Value} {vs : List (String × (Value → Value))} {e o : Option Value}
    {es out : List (Option Value)} (h : e.map f = o) (t : seeAll vs es = out) :
    seeAll ((k, f) :: vs) (e :: es) = o :: out := by
  rw [seeAll, h, t]

theorem seeAll_nil : seeAll [] [] = [] := rfl

theorem seeAll_cons_inv {k : String} {f : Value → Value} {vs : List (String × (Value → Value))}
    {es : List (Option Value)} {o : Option Value} {out : List (Option Value)}
    (h : seeAll ((k, f) :: vs) es = o :: out) : ∃ e es', es = e :: es' ∧ e.map f = o ∧ seeAll vs es' = out := by
  cases es with
  | nil => cases h
  | cons e es => exact ⟨e, es, rfl, (List.cons.inj h).1, (List.cons.inj h).2⟩

theorem seeAll_nil_inv {es : List (Option Value)} (h : seeAll [] es = []) : es = [] := by
  cases es with
  | nil => rfl
  | cons _ _ => cases h

theorem lookup_cons_self {k : String} {f : Value → Value} {vs : List (String × (Value → Value))} :
    List.lookup k ((k, f) :: vs) = some f := by
  simp [List.lookup]

theorem lookup_cons_ne {k k' : String} {f : Value → Value} {vs : List (String × (Value → Value))} (h : k ≠ k') :
    List.lookup k ((k', f) :: vs) = List.lookup k vs := by
  simp [List.lookup, beq_false_of_ne h]

theorem lookup_of_mem : ∀ {views : List (String × (Value → Value))} {k : String} {f : Value → Value},
    (views.map (·.1)).Nodup → (k, f) ∈ views → List.lookup k views = some f
  | (k', f') :: vs, k, f, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with h | h
    · cases h
      exact lookup_cons_self
    · have hk : k ≠ k' := fun hk => hnd.1 (hk ▸ List.mem_map_of_mem (f := (·.1)) h)
      rw [lookup_cons_ne hk]
      exact lookup_of_mem hnd.2 h

private theorem contains_of_lookup {k : String} : ∀ {views : List (String × (Value → Value))},
    (views.map (·.1)).contains k = (List.lookup k views).isSome
  | [] => rfl
  | (k', f) :: vs => by
    by_cases h : k = k'
    · subst h
      simp
    · rw [lookup_cons_ne h, ← contains_of_lookup]
      simp [h]

theorem keepWith_eq (views : List (String × (Value → Value))) (w : Value) :
    Value.keepWith views w = match only (views.map (·.1)) w with
      | .table ⟨ms⟩ => .table ⟨ms.map (see views)⟩
      | v => v := by
  cases w with
  | table ms =>
    obtain ⟨ms⟩ := ms
    show Value.table ⟨_⟩ = Value.table ⟨_⟩
    congr 2
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      obtain ⟨k, v⟩ := m
      have hc : (views.map (·.1)).contains k = (List.lookup k views).isSome := contains_of_lookup
      rw [List.filterMap_cons, List.filter_cons]
      cases hl : List.lookup k views with
      | none =>
        rw [hl] at hc
        simp only [hl, Option.map_none, hc, Option.isSome_none, Bool.false_eq_true, ite_false]
        exact ih
      | some f =>
        rw [hl] at hc
        simp only [hl, Option.map_some, hc, Option.isSome_some, ite_true, List.map_cons, see]
        exact congrArg _ ih
  | _ => rfl

private theorem map_see_cons {k : String} {f : Value → Value} {vs : List (String × (Value → Value))} :
    ∀ {l : List (String × Value)}, (∀ m ∈ l, m.1 ≠ k) → l.map (see ((k, f) :: vs)) = l.map (see vs)
  | [], _ => rfl
  | m :: l, h => by
    rw [List.map_cons, List.map_cons, map_see_cons fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp only [see, lookup_cons_ne (h m List.mem_cons_self)]

private theorem map_see_present : ∀ {schema : List (String × Bool)} {views : List (String × (Value → Value))}
    {es : List (Option Value)}, views.map (·.1) = schema.map (·.1) → (schema.map (·.1)).Nodup →
    (present schema es).map (see views) = present schema (seeAll views es)
  | [], [], es, _, _ => by cases es <;> rfl
  | [], _ :: _, _, hkeys, _ => by simp at hkeys
  | _ :: _, [], _, hkeys, _ => by simp at hkeys
  | (k, b) :: schema, (k', f) :: views, es, hkeys, hnd => by
    simp only [List.map_cons, List.cons.injEq] at hkeys
    obtain ⟨rfl, hkeys⟩ := hkeys
    rw [List.map_cons, List.nodup_cons] at hnd
    cases es with
    | nil => rfl
    | cons e es =>
      have hne : ∀ m ∈ present schema es, m.1 ≠ k' := fun m hm hk => hnd.1 (hk ▸ present_keys_mem hm)
      cases e with
      | none =>
        show (present schema es).map _ = present schema (seeAll views es)
        rw [map_see_cons hne]
        exact map_see_present hkeys hnd.2
      | some v =>
        show see ((k', f) :: views) (k', v) :: (present schema es).map _ = (k', f v) :: present schema (seeAll views es)
        rw [map_see_cons hne, map_see_present hkeys hnd.2]
        simp [see]

theorem keepWith_of_fields {name : String} {schema : List (String × Bool)} {views : List (String × (Value → Value))}
    {w : Value} {es : List (Option Value)} (hkeys : views.map (·.1) = schema.map (·.1))
    (hsorted : keysIncrease (schema.map (·.1)) = true) (h : fields name schema w = .ok es) :
    Value.keepWith views w = record schema (seeAll views es) := by
  obtain ⟨ms, hms, rfl, -⟩ := fields_ok h
  rw [keepWith_eq, hkeys, hms]
  show Value.table ⟨(present schema es).map (see views)⟩ = Value.table ⟨present schema (seeAll views es)⟩
  rw [map_see_present hkeys (nodup_of_increase hsorted)]

private theorem unsee : ∀ {schema : List (String × Bool)} {es0 : List (Option Value)}
    {views : List (String × (Value → Value))} {ms : List (String × Value)},
    Fits schema es0 → views.map (·.1) = schema.map (·.1) → (schema.map (·.1)).Nodup →
    ms.map (see views) = present schema es0 →
    ∃ es, ms = present schema es ∧ Fits schema es ∧ seeAll views es = es0
  | _, _, [], [], .nil, _, _, _ => ⟨[], rfl, .nil, rfl⟩
  | _, _, [], _ :: _, .nil, _, _, h => by cases h
  | _, _, _ :: _, _, .nil, hkeys, _, _ => by simp at hkeys
  | _, _, [], _, .req _, hkeys, _, _ => by simp at hkeys
  | _, _, [], _, .opt _, hkeys, _, _ => by simp at hkeys
  | _, _, (k', f) :: views, ms, @Fits.req k v s es0 hfit, hkeys, hnd, h => by
    simp only [List.map_cons, List.cons.injEq] at hkeys
    obtain ⟨rfl, hkeys⟩ := hkeys
    rw [List.map_cons, List.nodup_cons] at hnd
    cases ms with
    | nil => cases h
    | cons m ms =>
      obtain ⟨hm, hms⟩ := List.cons.inj h
      obtain ⟨mk, mv⟩ := m
      simp only [see, Prod.mk.injEq] at hm
      obtain ⟨rfl, hmv⟩ := hm
      rw [lookup_cons_self] at hmv
      dsimp only at hmv
      have hne : ∀ m ∈ ms, m.1 ≠ mk := fun m hm hk => hnd.1 (by
        have : m.1 ∈ (present s es0).map (·.1) := by
          rw [← hms, List.map_map]
          exact List.mem_map_of_mem (f := fun m => (see ((mk, f) :: views) m).1) hm
        obtain ⟨m', hm', he⟩ := List.mem_map.mp this
        exact hk ▸ he ▸ present_keys_mem hm')
      rw [map_see_cons hne] at hms
      obtain ⟨es, rfl, hfit', hs⟩ := unsee hfit hkeys hnd.2 hms
      exact ⟨some mv :: es, rfl, .req hfit', by rw [seeAll, hs, Option.map_some, hmv]⟩
  | _, _, (k', f) :: views, ms, @Fits.opt k o s es0 hfit, hkeys, hnd, h => by
    simp only [List.map_cons, List.cons.injEq] at hkeys
    obtain ⟨rfl, hkeys⟩ := hkeys
    rw [List.map_cons, List.nodup_cons] at hnd
    cases o with
    | none =>
      have hne : ∀ m ∈ ms, m.1 ≠ k' := fun m hm hk => hnd.1 (by
        have : m.1 ∈ (present s es0).map (·.1) := by
          rw [show present ((k', true) :: s) (none :: es0) = present s es0 from rfl] at h
          rw [← h, List.map_map]
          exact List.mem_map_of_mem (f := fun m => (see ((k', f) :: views) m).1) hm
        obtain ⟨m', hm', he⟩ := List.mem_map.mp this
        exact hk ▸ he ▸ present_keys_mem hm')
      rw [show present ((k', true) :: s) (none :: es0) = present s es0 from rfl, map_see_cons hne] at h
      obtain ⟨es, rfl, hfit', hs⟩ := unsee hfit hkeys hnd.2 h
      exact ⟨none :: es, rfl, .opt hfit', by rw [seeAll, hs]; rfl⟩
    | some v =>
      cases ms with
      | nil => cases h
      | cons m ms =>
        obtain ⟨hm, hms⟩ := List.cons.inj h
        obtain ⟨mk, mv⟩ := m
        simp only [see, Prod.mk.injEq] at hm
        obtain ⟨rfl, hmv⟩ := hm
        rw [lookup_cons_self] at hmv
        dsimp only at hmv
        have hne : ∀ m ∈ ms, m.1 ≠ mk := fun m hm hk => hnd.1 (by
          have : m.1 ∈ (present s es0).map (·.1) := by
            rw [← hms, List.map_map]
            exact List.mem_map_of_mem (f := fun m => (see ((mk, f) :: views) m).1) hm
          obtain ⟨m', hm', he⟩ := List.mem_map.mp this
          exact hk ▸ he ▸ present_keys_mem hm')
        rw [map_see_cons hne] at hms
        obtain ⟨es, rfl, hfit', hs⟩ := unsee hfit hkeys hnd.2 hms
        exact ⟨some mv :: es, rfl, .opt hfit', by rw [seeAll, hs, Option.map_some, hmv]⟩

theorem fields_of_keepWith {name : String} {schema : List (String × Bool)} {views : List (String × (Value → Value))}
    {w : Value} {es0 : List (Option Value)} (hkeys : views.map (·.1) = schema.map (·.1))
    (hsorted : keysIncrease (schema.map (·.1)) = true) (hfit : Fits schema es0)
    (h : Value.keepWith views w = record schema es0) : ∃ es, fields name schema w = .ok es ∧ seeAll views es = es0 := by
  rw [keepWith_eq, hkeys] at h
  unfold fields
  cases hu : only (schema.map (·.1)) w with
  | table ms =>
    obtain ⟨ms⟩ := ms
    simp only [hu] at h
    have h' : ms.map (see views) = present schema es0 := by
      have := congrArg (fun v => match v with | .table a => a.toList | _ => []) h
      simpa [record] using this
    obtain ⟨es, rfl, hfit', hs⟩ := unsee hfit hkeys (nodup_of_increase hsorted) h'
    exact ⟨es, slots_present hsorted hfit', hs⟩
  | _ => simp only [hu] at h; cases h

structure Rv (β : Type u) : Type where
  views : List (String × (Value → Value))

def Rv.pure {β : Type u} (_ : β) : Rv β := ⟨[]⟩

def Rv.ap {α β : Type u} [FromValue α] (f : Rv (α → β)) (key : String) : Rv β :=
  ⟨f.views ++ [(key, FromValue.view (α := α))]⟩

def Rv.apOpt {α β : Type u} [FromValue α] (f : Rv (Option α → β)) (key : String) : Rv β :=
  ⟨f.views ++ [(key, FromValue.view (α := α))]⟩

def Rv.apRec {α β : Type u} (f : Rv (α → β)) (key : String) (view : Value → Value) : Rv β :=
  ⟨f.views ++ [(key, view)]⟩

structure NView (α : Type u) : Type where
  run : Value → Value

def NView.self {α : Type u} (view : Value → Value) : NView α := ⟨view⟩

def NView.closed {α : Type u} [FromValue α] : NView α := ⟨FromValue.view (α := α)⟩

def NView.arr {α : Type u} (v : NView α) : NView (Array α) := ⟨arrView v.run⟩

def NView.list {α : Type u} (v : NView α) : NView (List α) := ⟨arrView v.run⟩

def NView.opt {α : Type u} (v : NView α) : NView (Option α) := ⟨v.run⟩

def NView.prod {α β : Type u} (v : NView α) (w : NView β) : NView (α × β) := ⟨prodView v.run w.run⟩

def Rv.apNest {α β : Type u} (f : Rv (α → β)) (key : String) (v : NView α) : Rv β :=
  ⟨f.views ++ [(key, v.run)]⟩

def Rv.apNestOpt {α β : Type u} (f : Rv (Option α → β)) (key : String) (v : NView α) : Rv β :=
  ⟨f.views ++ [(key, v.run)]⟩

def firstView : List (String × (Value → Value)) → Value → Value
  | (_, f) :: _ => f
  | [] => id

def mapItems : List (String × (Value → Value)) → List Value → List Value
  | (_, f) :: fs, x :: xs => f x :: mapItems fs xs
  | [], xs => xs
  | _ :: _, [] => []

def itemsView (views : List (String × (Value → Value))) : Value → Value
  | .array ⟨xs⟩ => .array ⟨mapItems views xs⟩
  | v => v

theorem mapItems_cons {k : String} {f : Value → Value} {fs : List (String × (Value → Value))} {x o : Value}
    {xs outs : List Value} (h : f x = o) (t : mapItems fs xs = outs) : mapItems ((k, f) :: fs) (x :: xs) = o :: outs := by
  rw [mapItems, h, t]

theorem mapItems_nil : mapItems [] [] = [] := rfl

theorem itemsView_inv {views : List (String × (Value → Value))} {v : Value} {outs : List Value}
    (h : itemsView views v = .array ⟨outs⟩) : ∃ xs, v = .array ⟨xs⟩ ∧ mapItems views xs = outs := by
  cases v with
  | array xs =>
    obtain ⟨xs⟩ := xs
    exact ⟨xs, rfl, by simpa [itemsView] using h⟩
  | _ => cases h

theorem mapItems_cons_inv {k : String} {f : Value → Value} {fs : List (String × (Value → Value))} {xs : List Value}
    {o : Value} {outs : List Value} (h : mapItems ((k, f) :: fs) xs = o :: outs) :
    ∃ x xs', xs = x :: xs' ∧ f x = o ∧ mapItems fs xs' = outs := by
  cases xs with
  | nil => cases h
  | cons x xs => exact ⟨x, xs, rfl, (List.cons.inj h).1, (List.cons.inj h).2⟩

theorem mapItems_nil_inv {xs : List Value} (h : mapItems [] xs = []) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons _ _ => cases h

def Respects (step : (Value → Value) → Value → Value) : Prop :=
  ∀ (self self' : Value → Value) (v : Value), (∀ u, u.depth < v.depth → self u = self' u) → step self v = step self' v

private theorem fuelView_stable {step : (Value → Value) → Value → Value} (hs : Respects step) :
    ∀ (n m : Nat) (v : Value), v.depth < n → v.depth < m → fuelView step n v = fuelView step m v
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, m + 1, v, hn, hm => hs _ _ v fun u hu => fuelView_stable hs n m u (by omega) (by omega)

theorem fixView_eq {step : (Value → Value) → Value → Value} (hs : Respects step) (v : Value) :
    fixView step v = step (fixView step) v :=
  hs _ _ v fun u hu => fuelView_stable hs _ _ u hu (Nat.lt_succ_self _)

inductive Agree (n : Nat) : List (String × (Value → Value)) → List (String × (Value → Value)) → Prop
  | nil : Agree n [] []
  | cons {k : String} {f f' : Value → Value} {vs vs' : List (String × (Value → Value))} :
    (∀ u : Value, u.depth < n → f u = f' u) → Agree n vs vs' → Agree n ((k, f) :: vs) ((k, f') :: vs')

theorem Agree.mono {n m : Nat} (hle : n ≤ m) : ∀ {vs vs' : List (String × (Value → Value))},
    Agree m vs vs' → Agree n vs vs'
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (fun u hu => h u (by omega)) (t.mono hle)

theorem Agree.lookup {n : Nat} {k : String} {u : Value} (hu : u.depth < n) :
    ∀ {vs vs' : List (String × (Value → Value))}, Agree n vs vs' →
      (List.lookup k vs).map (fun f => f u) = (List.lookup k vs').map (fun f => f u)
  | _, _, .nil => rfl
  | _, _, .cons (k := k') h t => by
    by_cases hk : k = k'
    · subst hk
      simp [h u hu]
    · rw [lookup_cons_ne hk, lookup_cons_ne hk]
      exact Agree.lookup hu t

private theorem filterMap_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self,
      filterMap_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem keepWith_agree {views views' : List (String × (Value → Value))} {v : Value} (h : Agree v.depth views views') :
    Value.keepWith views v = Value.keepWith views' v := by
  cases v with
  | table ms =>
    obtain ⟨ms⟩ := ms
    show Value.table ⟨_⟩ = Value.table ⟨_⟩
    congr 2
    apply filterMap_congr
    rintro ⟨k, u⟩ hm
    have hu : u.depth < (Value.table ⟨ms⟩).depth := by
      have := depth_le_members hm
      simp only [Value.depth]
      omega
    have hl := Agree.lookup (k := k) hu h
    show Option.map (fun f => (k, f u)) (List.lookup k views) = Option.map (fun f => (k, f u)) (List.lookup k views')
    revert hl
    cases List.lookup k views <;> cases List.lookup k views' <;> simp
  | _ => rfl

private theorem mapItems_agree {n : Nat} : ∀ {views views' : List (String × (Value → Value))} {xs : List Value},
    Agree n views views' → (∀ x ∈ xs, x.depth < n) → mapItems views xs = mapItems views' xs
  | _, _, [], .nil, _ => rfl
  | _, _, _ :: _, .nil, _ => rfl
  | _, _, [], .cons _ _, _ => rfl
  | _, _, x :: xs, .cons h t, hx => by
    rw [mapItems, mapItems, h x (hx x List.mem_cons_self), mapItems_agree t fun y hy => hx y (List.mem_cons_of_mem _ hy)]

theorem itemsView_agree {views views' : List (String × (Value → Value))} {v : Value} (h : Agree v.depth views views') :
    itemsView views v = itemsView views' v := by
  cases v with
  | array xs =>
    obtain ⟨xs⟩ := xs
    show Value.array ⟨_⟩ = Value.array ⟨_⟩
    congr 2
    exact mapItems_agree h fun x hx => by
      have := depth_le_items hx
      simp only [Value.depth]
      omega
  | _ => rfl

theorem firstView_agree {n : Nat} {views views' : List (String × (Value → Value))} (h : Agree n views views')
    (u : Value) (hu : u.depth < n) : firstView views u = firstView views' u := by
  cases h with
  | nil => rfl
  | cons hf _ => exact hf u hu

inductive PartsBelow (n : Nat) : List (String × (Value → Value)) → Prop
  | nil : PartsBelow n []
  | cons {k : String} {f : Value → Value} {vs : List (String × (Value → Value))} :
    (∀ u : Value, u.depth < n → (f u).Part u) → PartsBelow n vs → PartsBelow n ((k, f) :: vs)

theorem PartsBelow.mono {n m : Nat} (hle : n ≤ m) : ∀ {vs : List (String × (Value → Value))},
    PartsBelow m vs → PartsBelow n vs
  | _, .nil => .nil
  | _, .cons h t => .cons (fun u hu => h u (by omega)) (t.mono hle)

theorem PartsBelow.lookup {n : Nat} {k : String} {f : Value → Value} :
    ∀ {vs : List (String × (Value → Value))}, PartsBelow n vs → List.lookup k vs = some f →
      ∀ u : Value, u.depth < n → (f u).Part u
  | _, .nil, h => by cases h
  | _, .cons (k := k') hf t, h => by
    by_cases hk : k = k'
    · subst hk
      rw [lookup_cons_self] at h
      cases h
      exact hf
    · rw [lookup_cons_ne hk] at h
      exact t.lookup h

private theorem filterMap_partBelow {views : List (String × (Value → Value))} {n : Nat} (h : PartsBelow n views) :
    ∀ ms : List (String × Value), (∀ m ∈ ms, m.2.depth < n) →
      MembersPart (ms.filterMap fun (k, v) => (List.lookup k views).map fun f => (k, f v)) ms
  | [], _ => .nil
  | (k, v) :: ms, hd => by
    cases hl : List.lookup k views with
    | none =>
      simp only [List.filterMap_cons, hl, Option.map_none]
      exact .drop (filterMap_partBelow h ms fun m hm => hd m (List.mem_cons_of_mem _ hm))
    | some f =>
      simp only [List.filterMap_cons, hl, Option.map_some]
      exact .keep (h.lookup hl v (hd (k, v) List.mem_cons_self))
        (filterMap_partBelow h ms fun m hm => hd m (List.mem_cons_of_mem _ hm))

theorem keepWith_partBelow {views : List (String × (Value → Value))} {v : Value} (h : PartsBelow v.depth views) :
    (Value.keepWith views v).Part v := by
  cases v with
  | table ms =>
    obtain ⟨ms⟩ := ms
    exact .table (filterMap_partBelow h ms fun ⟨k, u⟩ hm => by
      have := depth_le_members hm
      simp only [Value.depth]
      omega)
  | _ => exact Value.Part.refl _

private theorem mapItems_partBelow {n : Nat} : ∀ {views : List (String × (Value → Value))} {xs : List Value},
    PartsBelow n views → (∀ x ∈ xs, x.depth < n) → ItemsPart (mapItems views xs) xs
  | [], xs, _, _ => ItemsPart.refl xs
  | _ :: _, [], _, _ => .nil
  | (_, _) :: _, x :: _, .cons hf t, hx =>
    .cons (hf x (hx x List.mem_cons_self)) (mapItems_partBelow t fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem itemsView_partBelow {views : List (String × (Value → Value))} {v : Value} (h : PartsBelow v.depth views) :
    (itemsView views v).Part v := by
  cases v with
  | array xs =>
    obtain ⟨xs⟩ := xs
    exact .array (mapItems_partBelow h fun x hx => by
      have := depth_le_items hx
      simp only [Value.depth]
      omega)
  | _ => exact Value.Part.refl _

theorem firstView_partBelow {n : Nat} {views : List (String × (Value → Value))} (h : PartsBelow n views)
    (u : Value) (hu : u.depth < n) : (firstView views u).Part u := by
  cases h with
  | nil => exact Value.Part.refl u
  | cons hf _ => exact hf u hu

theorem fixView_part {step : (Value → Value) → Value → Value}
    (hs : ∀ (self : Value → Value) (v : Value), (∀ u, u.depth < v.depth → (self u).Part u) → (step self v).Part v)
    (w : Value) : (fixView step w).Part w := by
  have key : ∀ (n : Nat) (v : Value), v.depth < n → (fuelView step n v).Part v := by
    intro n
    induction n with
    | zero => exact fun v h => absurd h (Nat.not_lt_zero _)
    | succ n ih => exact fun v _ => hs _ v fun u hu => ih u (by omega)
  exact key _ w (Nat.lt_succ_self _)

theorem some_of_map {f : Value → Value} {p : Option Value} {q : Value} (h : p.map f = some q) :
    ∃ v, p = some v ∧ f v = q := by
  cases p with
  | none => cases h
  | some v => exact ⟨v, rfl, Option.some.inj h⟩

def Rd (β : Type u) : Type u := List (Option Value) → Except String (β × List (Option Value))

@[inline] def Rd.pure {β : Type u} (b : β) : Rd β := fun es => .ok (b, es)

@[inline] def Rd.ap {α β : Type u} (f : Rd (α → β)) (read : Option Value → Except String α) : Rd β := fun es =>
  match f es with
  | .ok (g, e :: rest) =>
    match read e with
    | .ok a => .ok (g a, rest)
    | .error err => .error err
  | .ok (_, []) => .error "fewer fields than expected"
  | .error err => .error err

def decodeFields {β : Type u} (name : String) (schema : List (String × Bool)) (r : Rd β) (v : Value) :
    Except String β :=
  match fields name schema v with
  | .ok es =>
    match r es with
    | .ok (b, _) => .ok b
    | .error err => .error err
  | .error err => .error err

def Reads {β : Type u} (r : Rd β) (es : List (Option Value)) (b : β) (rest : List (Option Value)) : Prop :=
  r es = .ok (b, rest)

theorem Reads.pure {β : Type u} {b : β} {es : List (Option Value)} : Reads (Rd.pure b) es b es := rfl

theorem Reads.ap {α β : Type u} {f : Rd (α → β)} {read : Option Value → Except String α} {es rest : List (Option Value)}
    {g : α → β} {e : Option Value} {a : α} (hf : Reads f es g (e :: rest)) (hr : read e = .ok a) :
    Reads (Rd.ap f read) es (g a) rest := by
  unfold Reads at hf ⊢
  simp only [Rd.ap, hf, hr]

theorem decodeFields_record {β : Type u} {name : String} {schema : List (String × Bool)} {es : List (Option Value)}
    {r : Rd β} {b : β} {rest : List (Option Value)}
    (hsorted : keysIncrease (schema.map (·.1)) = true) (hfit : Fits schema es) (h : Reads r es b rest) :
    decodeFields name schema r (record schema es) = .ok b := by
  unfold Reads at h
  simp only [decodeFields, fields_record hsorted hfit, h]

theorem Rd.pure_ok {β : Type u} {b₀ b : β} {es rest : List (Option Value)} (h : Rd.pure b₀ es = .ok (b, rest)) :
    b₀ = b ∧ es = rest := by
  cases h
  exact ⟨rfl, rfl⟩

theorem Rd.ap_ok {α β : Type u} {f : Rd (α → β)} {read : Option Value → Except String α}
    {es rest : List (Option Value)} {b : β} (h : Rd.ap f read es = .ok (b, rest)) :
    ∃ g e a, f es = .ok (g, e :: rest) ∧ read e = .ok a ∧ g a = b := by
  unfold Rd.ap at h
  split at h
  · rename_i g e _ hf
    split at h
    · rename_i a hr
      cases h
      exact ⟨g, e, a, hf, hr, rfl⟩
    · cases h
  · cases h
  · cases h

theorem nil_of_length {l rest : List (Option Value)} (h : (l ++ rest).length = l.length) : rest = [] := by
  simpa using h

theorem decodeFields_ok {β : Type u} {name : String} {schema : List (String × Bool)} {r : Rd β} {v : Value}
    {b : β} (h : decodeFields name schema r v = .ok b) :
    ∃ es rest, fields name schema v = .ok es ∧ es.length = schema.length ∧ r es = .ok (b, rest) := by
  unfold decodeFields at h
  split at h
  · rename_i es hf
    split at h
    · rename_i rest hr
      cases h
      obtain ⟨_, _, _, hlen⟩ := fields_ok hf
      exact ⟨es, rest, hf, hlen, hr⟩
    · cases h
  · cases h

theorem decodeFields_of_fields {β : Type u} {name : String} {schema : List (String × Bool)} {r : Rd β} {v : Value}
    {es : List (Option Value)} {b : β} {rest : List (Option Value)} (hf : fields name schema v = .ok es)
    (h : Reads r es b rest) : decodeFields name schema r v = .ok b := by
  unfold Reads at h
  simp only [decodeFields, hf, h]

def dispatch {α : Type u} (tag : String) (p : Option Value) :
    List (String × (Option Value → Except String α)) → Except String α
  | [] => .error s!"unknown constructor {pushString "" tag}"
  | (k, alt) :: rest => if k == tag then alt p else dispatch tag p rest

def decodeTagged {α : Type u} (alts : List (String × (Option Value → Except String α))) (v : Value) :
    Except String α :=
  match tag? (only (alts.map (·.1)) v) with
  | .ok (tag, p) => dispatch tag p alts
  | .error e => .error e

def noArgs {α : Type u} (name : String) (c : α) : Option Value → Except String α
  | none => .ok c
  | some _ => .error s!"constructor {name} takes no arguments"

def withPayload {α : Type u} (name : String) (f : Value → Except String α) : Option Value → Except String α
  | some p => withContext name (f p)
  | none => .error s!"constructor {name} takes arguments"

def decodeItems {β : Type u} (name : String) (n : Nat) (r : Rd β) : Value → Except String β
  | .array ⟨xs⟩ =>
    if xs.length = n then
      match r (xs.map some) with
      | .ok (b, _) => .ok b
      | .error err => .error err
    else typeMismatch s!"an array of {n} items ({name})" (.array ⟨xs⟩)
  | v => typeMismatch s!"an array of {n} items ({name})" v

theorem dispatch_of_mem {α : Type u} {tag : String} {p : Option Value} :
    ∀ {alts : List (String × (Option Value → Except String α))} {alt},
      (alts.map (·.1)).Nodup → (tag, alt) ∈ alts → dispatch tag p alts = alt p
  | (k, f) :: rest, alt, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with h | h
    · cases h; simp [dispatch]
    · have hk : k ≠ tag := fun hk => hnd.1 (hk ▸ List.mem_map_of_mem (f := (·.1)) h)
      simp only [dispatch, beq_iff_eq, hk, ite_false]
      exact dispatch_of_mem hnd.2 h

theorem only_ofTag {keys : List String} {n : String} {p : Option Value} (h : n ∈ keys) :
    only keys (ofTag (n, p)) = ofTag (n, p) := by
  cases p with
  | none => rfl
  | some q =>
    show Value.table ⟨[(n, q)].filter _⟩ = _
    simp [h]
    rfl

theorem decodeTagged_ofTag {α : Type u} {alts : List (String × (Option Value → Except String α))} {n : String}
    {p : Option Value} {alt} (hnd : (alts.map (·.1)).Nodup) (hmem : (n, alt) ∈ alts) :
    decodeTagged alts (ofTag (n, p)) = alt p := by
  simp only [decodeTagged, only_ofTag (List.mem_map_of_mem (f := (·.1)) hmem), tag?_ofTag]
  exact dispatch_of_mem hnd hmem

inductive AltsView {α : Type u} (enc : α → Value) :
    List (String × (Option Value → Except String α)) → List (String × (Value → Value)) → Prop
  | nil : AltsView enc [] []
  | cons {k : String} {alt : Option Value → Except String α} {f : Value → Value}
      {rest : List (String × (Option Value → Except String α))} {views : List (String × (Value → Value))} :
    (∀ p a, alt p = .ok a → ofTag (k, p.map f) = enc a) → AltsView enc rest views →
      AltsView enc ((k, alt) :: rest) ((k, f) :: views)

theorem AltsView.keys {α : Type u} {enc : α → Value} :
    ∀ {alts : List (String × (Option Value → Except String α))} {views : List (String × (Value → Value))},
      AltsView enc alts views → views.map (·.1) = alts.map (·.1)
  | _, _, .nil => rfl
  | _, _, .cons _ h => by rw [List.map_cons, List.map_cons, h.keys]

def seeTag (views : List (String × (Value → Value))) (k : String) : Value → Value :=
  match List.lookup k views with
  | some f => f
  | none => id

private theorem dispatch_view {α : Type u} {enc : α → Value} {tag : String} {p : Option Value} {a : α} :
    ∀ {alts : List (String × (Option Value → Except String α))} {views : List (String × (Value → Value))},
      AltsView enc alts views → dispatch tag p alts = .ok a → ofTag (tag, p.map (seeTag views tag)) = enc a
  | _, _, .nil, h => by cases h
  | _, _, .cons (k := k) hk hrest, h => by
    unfold dispatch at h
    by_cases hkt : (k == tag) = true
    · rw [ite_eq_left hkt] at h
      obtain rfl := beq_iff_eq.mp hkt
      simp only [seeTag, lookup_cons_self]
      exact hk p a h
    · rw [ite_eq_right hkt] at h
      have hne : tag ≠ k := fun he => hkt (by rw [he]; exact beq_self_eq_true k)
      simp only [seeTag, lookup_cons_ne hne]
      exact dispatch_view hrest h

theorem decodeTagged_sound {α : Type u} {enc : α → Value} {alts : List (String × (Option Value → Except String α))}
    {views : List (String × (Value → Value))} (h : AltsView enc alts views) (a : α) (w : Value)
    (hw : decodeTagged alts w = .ok a) : Value.keepWith views w = enc a := by
  unfold decodeTagged at hw
  split at hw
  · rename_i tag p ht
    have hv := tag?_ok ht
    rw [← dispatch_view h hw, keepWith_eq, h.keys, hv]
    cases p with
    | none => rfl
    | some q =>
      show Value.table ⟨[(tag, q)].map (see views)⟩ = ofTag (tag, some (seeTag views tag q))
      simp only [List.map_cons, List.map_nil, see, seeTag]
      cases List.lookup tag views <;> rfl
  · cases hw

theorem decodeTagged_of_view {α : Type u} {alts : List (String × (Option Value → Except String α))}
    {views : List (String × (Value → Value))} {k : String} {alt : Option Value → Except String α}
    {f : Value → Value} {q : Option Value} {a : α} {w : Value}
    (hnd : (alts.map (·.1)).Nodup) (hkeys : views.map (·.1) = alts.map (·.1))
    (halt : (k, alt) ∈ alts) (hf : (k, f) ∈ views)
    (hw : Value.keepWith views w = ofTag (k, q)) (hp : ∀ p, p.map f = q → alt p = .ok a) :
    decodeTagged alts w = .ok a := by
  have hl : List.lookup k views = some f := lookup_of_mem (hkeys ▸ hnd) hf
  rw [keepWith_eq, hkeys] at hw
  unfold decodeTagged
  cases hu : only (alts.map (·.1)) w with
  | table ms =>
    obtain ⟨ms⟩ := ms
    simp only [hu] at hw
    cases q with
    | none => cases hw
    | some q0 =>
      have hms : ms.map (see views) = [(k, q0)] := by
        have := congrArg (fun v => match v with | .table a => a.toList | _ => []) hw
        simpa [ofTag] using this
      match ms, hms with
      | [(mk, mv)], hms =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, see, Prod.mk.injEq] at hms
        obtain ⟨rfl, hmv⟩ := hms
        rw [hl] at hmv
        dsimp only at hmv
        show dispatch mk (some mv) alts = _
        rw [dispatch_of_mem hnd halt]
        exact hp (some mv) (by rw [Option.map_some, hmv])
  | string s =>
    simp only [hu] at hw
    cases q with
    | none =>
      cases hw
      show dispatch k none alts = _
      rw [dispatch_of_mem hnd halt]
      exact hp none rfl
    | some _ => cases hw
  | _ => simp only [hu] at hw; cases q <;> cases hw

theorem single_sound {α γ : Type u} {name k : String} {read : Value → Except String γ} {g : γ → α}
    {f : Value → Value} {enc : γ → Value} {p : Option Value} {a : α}
    (h : withPayload name (fun p => g <$> read p) p = .ok a) (hl : Lawful read f enc) :
    ∃ x, g x = a ∧ ofTag (k, p.map f) = ofTag (k, some (enc x)) := by
  cases p with
  | none => cases h
  | some v =>
    obtain ⟨x, hx, rfl⟩ := map_ok (withContext_ok h)
    exact ⟨x, rfl, by rw [Option.map_some, (hl x v).mp hx]⟩

theorem single_see {α γ : Type u} {name : String} {read : Value → Except String γ} {g : γ → α}
    {f : Value → Value} {enc : γ → Value} {p : Option Value} {x : γ}
    (hp : p.map f = some (enc x)) (hl : Lawful read f enc) :
    withPayload name (fun p => g <$> read p) p = .ok (g x) := by
  obtain ⟨v, rfl, hv⟩ := some_of_map hp
  simp only [withPayload, (hl x v).mpr hv]
  rfl

theorem noArgs_see {α : Type u} {name : String} {c : α} {f : Value → Value} {p : Option Value}
    (hp : p.map f = none) : noArgs name c p = .ok c := by
  cases p with
  | none => rfl
  | some _ => cases hp

theorem withPayload_of {α : Type u} {name : String} {f : Value → Except String α} {v : Value} {b : α}
    (h : f v = .ok b) : withPayload name f (some v) = .ok b := by
  simp only [withPayload, h]
  rfl

theorem withPayload_fields {β : Type u} {name : String} {schema : List (String × Bool)} {es : List (Option Value)}
    {r : Rd β} {b : β} {rest : List (Option Value)}
    (hsorted : keysIncrease (schema.map (·.1)) = true) (hfit : Fits schema es) (h : Reads r es b rest) :
    withPayload name (decodeFields name schema r) (some (record schema es)) = .ok b := by
  simp only [withPayload, decodeFields_record hsorted hfit h]; rfl

theorem withPayload_map {α β : Type u} {name : String} {read : Value → Except String α} {f : α → β} {v : Value} {a : α}
    (h : read v = .ok a) : withPayload name (fun p => f <$> read p) (some v) = .ok (f a) := by
  simp only [withPayload, h]; rfl

theorem withPayload_items {β : Type u} {name : String} {n : Nat} {xs : List Value} {r : Rd β} {b : β}
    {rest : List (Option Value)} (hlen : xs.length = n) (h : Reads r (xs.map some) b rest) :
    withPayload name (decodeItems name n r) (some (.array ⟨xs⟩)) = .ok b := by
  unfold Reads at h
  simp only [withPayload, decodeItems, hlen, ite_true, h]; rfl

theorem noArgs_none {α : Type u} {name : String} {c : α} : noArgs name c none = .ok c := rfl

theorem noArgs_ok {α : Type u} {name : String} {c : α} {p : Option Value} {a : α} (h : noArgs name c p = .ok a) :
    p = none ∧ c = a := by
  cases p with
  | none => exact ⟨rfl, Except.ok.inj h⟩
  | some _ => cases h

theorem withPayload_ok {α : Type u} {name : String} {f : Value → Except String α} {p : Option Value} {a : α}
    (h : withPayload name f p = .ok a) : ∃ v, p = some v ∧ f v = .ok a := by
  cases p with
  | none => cases h
  | some v => exact ⟨v, rfl, withContext_ok h⟩

theorem decodeItems_ok {β : Type u} {name : String} {n : Nat} {r : Rd β} {v : Value} {b : β}
    (h : decodeItems name n r v = .ok b) :
    ∃ es rest, v = .array ⟨es.filterMap id⟩ ∧ es.length = n ∧ r es = .ok (b, rest) := by
  cases v with
  | array xs =>
    obtain ⟨xs⟩ := xs
    rw [decodeItems] at h
    by_cases hlen : xs.length = n
    · rw [ite_eq_left hlen] at h
      split at h
      · rename_i rest hr
        cases h
        exact ⟨xs.map some, rest, by simp, by simpa using hlen, hr⟩
      · cases h
    · rw [ite_eq_right hlen] at h
      cases h
  | _ => cases h

theorem itemsValid_nil : itemsValid [] = true := rfl

private theorem dispatch_mem {α : Type u} {tag : String} {p : Option Value} {a : α} :
    ∀ {alts : List (String × (Option Value → Except String α))}, dispatch tag p alts = .ok a → tag ∈ alts.map (·.1)
  | [], h => by cases h
  | (k, _) :: rest, h => by
    unfold dispatch at h
    by_cases hk : (k == tag) = true
    · exact List.mem_cons.mpr (.inl (beq_iff_eq.mp hk).symm)
    · rw [ite_eq_right hk] at h
      exact List.mem_cons_of_mem _ (dispatch_mem h)

def decodeWith {α : Type u} (read : Value → Except String (String × Option Value))
    (alts : List (String × (Option Value → Except String α))) (v : Value) : Except String α :=
  match read v with
  | .ok (tag, p) => dispatch tag p alts
  | .error e => .error e

inductive AltsViewW {α : Type u} (wrap : String × Option Value → Value) (enc : α → Value) :
    List (String × (Option Value → Except String α)) → List (String × (Value → Value)) → Prop
  | nil : AltsViewW wrap enc [] []
  | cons {k : String} {alt : Option Value → Except String α} {f : Value → Value}
      {rest : List (String × (Option Value → Except String α))} {views : List (String × (Value → Value))} :
    (∀ p a, alt p = .ok a → wrap (k, p.map f) = enc a) → AltsViewW wrap enc rest views →
      AltsViewW wrap enc ((k, alt) :: rest) ((k, f) :: views)

private theorem AltsViewW.keys {α : Type u} {wrap : String × Option Value → Value} {enc : α → Value} :
    ∀ {alts : List (String × (Option Value → Except String α))} {views : List (String × (Value → Value))},
      AltsViewW wrap enc alts views → views.map (·.1) = alts.map (·.1)
  | _, _, .nil => rfl
  | _, _, .cons _ h => by rw [List.map_cons, List.map_cons, h.keys]

private theorem dispatch_viewW {α : Type u} {wrap : String × Option Value → Value} {enc : α → Value} {tag : String}
    {p : Option Value} {a : α} :
    ∀ {alts : List (String × (Option Value → Except String α))} {views : List (String × (Value → Value))},
      AltsViewW wrap enc alts views → dispatch tag p alts = .ok a → wrap (tag, p.map (seeTag views tag)) = enc a
  | _, _, .nil, h => by cases h
  | _, _, .cons (k := k) hk hrest, h => by
    unfold dispatch at h
    by_cases hkt : (k == tag) = true
    · rw [ite_eq_left hkt] at h
      obtain rfl := beq_iff_eq.mp hkt
      simp only [seeTag, lookup_cons_self]
      exact hk p a h
    · rw [ite_eq_right hkt] at h
      have hne : tag ≠ k := fun he => hkt (by rw [he]; exact beq_self_eq_true k)
      simp only [seeTag, lookup_cons_ne hne]
      exact dispatch_viewW hrest h

theorem decodeWith_ofTag {α : Type u} {read : Value → Except String (String × Option Value)}
    {alts : List (String × (Option Value → Except String α))} {w : Value} {n : String} {p : Option Value}
    {alt : Option Value → Except String α}
    (hr : read w = .ok (n, p)) (hnd : (alts.map (·.1)).Nodup) (hmem : (n, alt) ∈ alts) :
    decodeWith read alts w = alt p := by
  simp only [decodeWith, hr]
  exact dispatch_of_mem hnd hmem

theorem decodeWith_sound {α : Type u} {read : Value → Except String (String × Option Value)}
    {wrap : String × Option Value → Value} {see : Value → Value} {enc : α → Value}
    {alts : List (String × (Option Value → Except String α))} {views : List (String × (Value → Value))}
    (h : AltsViewW wrap enc alts views)
    (hs : ∀ w k p, read w = .ok (k, p) → k ∈ views.map (·.1) → see w = wrap (k, p.map (seeTag views k)))
    (a : α) (w : Value) (hw : decodeWith read alts w = .ok a) : see w = enc a := by
  unfold decodeWith at hw
  split at hw
  · rename_i tag p ht
    rw [hs w tag p ht (h.keys ▸ dispatch_mem hw)]
    exact dispatch_viewW h hw
  · cases hw

private theorem seeTag_eq (views : List (String × (Value → Value))) (k : String) :
    seeTag views k = (List.lookup k views).getD id := by
  unfold seeTag
  cases List.lookup k views <;> rfl

theorem decodeWith_of_view {α : Type u} {read : Value → Except String (String × Option Value)}
    {wrap : String × Option Value → Value} {see : Value → Value}
    {alts : List (String × (Option Value → Except String α))} {views : List (String × (Value → Value))}
    {k : String} {alt : Option Value → Except String α} {f : Value → Value} {q : Option Value} {a : α} {w : Value}
    (hnd : (alts.map (·.1)).Nodup) (hkeys : views.map (·.1) = alts.map (·.1))
    (halt : (k, alt) ∈ alts) (hf : (k, f) ∈ views)
    (hof : see w = wrap (k, q) → ∃ p, read w = .ok (k, p) ∧ p.map (seeTag views k) = q)
    (hw : see w = wrap (k, q)) (hp : ∀ p, p.map f = q → alt p = .ok a) : decodeWith read alts w = .ok a := by
  obtain ⟨p, hrp, hpq⟩ := hof hw
  have hl : seeTag views k = f := by rw [seeTag_eq, lookup_of_mem (hkeys ▸ hnd) hf]; rfl
  simp only [decodeWith, hrp]
  rw [dispatch_of_mem hnd halt]
  exact hp p (hl ▸ hpq)

private theorem lookup_some_of_mem {β : Type u} {k : String} :
    ∀ {l : List (String × β)}, k ∈ l.map (·.1) → ∃ b, List.lookup k l = some b
  | (k', b) :: l, h => by
    by_cases hk : (k == k') = true
    · exact ⟨b, by simp [List.lookup, hk]⟩
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (beq_iff_eq.mpr h) hk
      · obtain ⟨b', hb'⟩ := lookup_some_of_mem h
        exact ⟨b', by simp only [List.lookup, Bool.not_eq_true] at hk ⊢; simp [hk, hb']⟩

private theorem lookup_filter_contains {keys : List String} {k : String} (hk : keys.contains k = true) :
    ∀ ms : List (String × Value), List.lookup k (ms.filter fun m => keys.contains m.1) = List.lookup k ms
  | [] => rfl
  | (k', v) :: ms => by
    rw [List.filter_cons]
    by_cases hc : keys.contains k' = true
    · rw [ite_eq_left hc]
      cases h : (k == k')
      · simp only [List.lookup, h]
        exact lookup_filter_contains hk ms
      · simp only [List.lookup, h]
    · rw [ite_eq_right hc]
      have hne : (k == k') = false := by
        cases h : (k == k')
        · rfl
        · exact absurd ((beq_iff_eq.mp h) ▸ hk) hc
      rw [lookup_filter_contains hk ms]
      simp only [List.lookup, hne]

private theorem tagOf_only {keys : List String} {tag : String} (hk : keys.contains tag = true) (v : Value) :
    Value.tagOf tag (only keys v) = Value.tagOf tag v := by
  cases v with
  | table ms =>
    obtain ⟨ms⟩ := ms
    simp only [only, Value.tagOf, lookup_filter_contains hk ms]
  | _ => rfl

private theorem repeats_only {keys : List String} {tag : String} (hk : keys.contains tag = true) (v : Value) :
    Value.repeats tag (only keys v) = Value.repeats tag v := by
  cases v with
  | table ms =>
    obtain ⟨ms⟩ := ms
    simp only [only, Value.repeats, List.countP_filter]
    congr 2
    apply List.countP_congr
    intro m _
    by_cases h : (m.1 == tag) = true
    · have hm : m.1 = tag := beq_iff_eq.mp h
      have hc : m.1 ∈ keys := by rw [hm]; simpa using hk
      simp [h, hc]
    · simp only [Bool.not_eq_true] at h
      simp [h]
  | _ => rfl

private theorem keepWith_pair (tag content : String) (f g : Value → Value) (w : Value) :
    Value.keepWith [(tag, f), (content, g)] w = match only [tag, content] w with
      | .table ⟨ms⟩ => .table ⟨ms.map (see [(tag, f), (content, g)])⟩
      | v => v :=
  keepWith_eq _ w

def constRead (k : String) : Value → Except String Unit
  | .string s => if s == k then .ok () else .error s!"expected the name {pushString "" k}"
  | v => typeMismatch "a constructor's name" v

theorem constRead_self (k : String) : constRead k (.string k) = .ok () := by
  simp [constRead]

theorem lawful_const (k : String) : Lawful (constRead k) id (fun (_ : Unit) => Value.string k) := by
  intro a w
  cases w with
  | string s =>
    by_cases h : s = k
    · subst h
      simp [constRead]
    · simp [constRead, h]
  | _ => simp [constRead, typeMismatch]

theorem mem_keys_of_mem {β : Type u} {k : String} {b : β} {l : List (String × β)} (h : (k, b) ∈ l) :
    k ∈ l.map (·.1) :=
  List.mem_map_of_mem (f := Prod.fst) h

theorem req_view_const {k key : String} {e : Option Value} {u : Unit} (h : req (constRead k) key e = .ok u) :
    e.map id = some (Value.string k) :=
  req_view (f := id) (enc := fun (_ : Unit) => Value.string k) h (lawful_const k)

theorem req_see_const {k key : String} {e : Option Value} (h : e.map id = some (Value.string k)) :
    req (constRead k) key e = .ok () :=
  req_see (enc := fun (_ : Unit) => Value.string k) (a := ()) h (lawful_const k)

theorem single_soundW {α γ : Type u} {wrap : String × Option Value → Value} {name k : String}
    {read : Value → Except String γ} {g : γ → α} {f : Value → Value} {enc : γ → Value} {p : Option Value} {a : α}
    (h : withPayload name (fun p => g <$> read p) p = .ok a) (hl : Lawful read f enc) :
    ∃ x, g x = a ∧ wrap (k, p.map f) = wrap (k, some (enc x)) := by
  cases p with
  | none => cases h
  | some v =>
    obtain ⟨x, hx, rfl⟩ := map_ok (withContext_ok h)
    exact ⟨x, rfl, by rw [Option.map_some, (hl x v).mp hx]⟩

def adjWrap (tag content : String) (tagFirst : Bool) : String × Option Value → Value
  | (k, none) => .table ⟨[(tag, .string k)]⟩
  | (k, some p) => if tagFirst then .table ⟨[(tag, .string k), (content, p)]⟩ else .table ⟨[(content, p), (tag, .string k)]⟩

theorem repeats_adjWrap {tag content : String} {tagFirst : Bool} (htc : tag ≠ content) (k : String)
    (p : Option Value) : Value.repeats tag (adjWrap tag content tagFirst (k, p)) = false := by
  cases p with
  | none => simp [adjWrap, Value.repeats]
  | some q => cases tagFirst <;> simp [adjWrap, Value.repeats, beq_false_of_ne (Ne.symm htc)]

def adjName : Value → Except String String
  | .string k => .ok k
  | x => typeMismatch "the name of a constructor" x

def adjRead (tag content : String) (tagFirst : Bool) (v : Value) : Except String (String × Option Value) :=
  match only [tag, content] v with
  | .table ⟨[(a, x)]⟩ => if a == tag then (fun k => (k, none)) <$> adjName x else .error s!"missing key {pushString "" tag}"
  | .table ⟨[(a, x), (b, y)]⟩ =>
    if tagFirst then
      if a == tag && b == content then (fun k => (k, some y)) <$> adjName x
      else .error s!"keys {pushString "" tag} and {pushString "" content} out of place"
    else if a == content && b == tag then (fun k => (k, some x)) <$> adjName y
      else .error s!"keys {pushString "" tag} and {pushString "" content} out of place"
  | .table _ => .error s!"missing key {pushString "" tag}, or a key repeated"
  | v => typeMismatch "a table" v

def decodeAdjacent {α : Type u} (tag content : String) (tagFirst : Bool)
    (alts : List (String × (Option Value → Except String α))) (v : Value) : Except String α :=
  decodeWith (adjRead tag content tagFirst) alts v

private theorem adjName_ok {x : Value} {k : String} (h : adjName x = .ok k) : x = .string k := by
  cases x <;> simp_all [adjName, typeMismatch]

theorem adjRead_wrap (tag content : String) (tagFirst : Bool) (k : String) (p : Option Value) :
    adjRead tag content tagFirst (adjWrap tag content tagFirst (k, p)) = .ok (k, p) := by
  cases p with
  | none => simp [adjWrap, adjRead, only, adjName, Functor.map, Except.map]
  | some q => cases tagFirst <;> simp [adjWrap, adjRead, only, adjName, Functor.map, Except.map]

private theorem adjRead_ok {tag content : String} {tagFirst : Bool} {v : Value} {k : String} {p : Option Value}
    (h : adjRead tag content tagFirst v = .ok (k, p)) : only [tag, content] v = adjWrap tag content tagFirst (k, p) := by
  unfold adjRead at h
  cases hv : only [tag, content] v with
  | table ms =>
    obtain ⟨ms⟩ := ms
    rw [hv] at h
    match ms, h with
    | [], h => simp at h
    | [(a, x)], h =>
      dsimp only at h
      by_cases ha : (a == tag) = true
      · rw [ite_eq_left ha] at h
        obtain ⟨k', hk', hkp⟩ := map_ok h
        cases hkp
        rw [adjName_ok hk', beq_iff_eq.mp ha]
        rfl
      · rw [ite_eq_right ha] at h
        cases h
    | [(a, x), (b, y)], h =>
      dsimp only at h
      cases tagFirst with
      | true =>
        by_cases hab : (a == tag && b == content) = true
        · simp only [ite_eq_left hab, ite_true] at h
          obtain ⟨k', hk', hkp⟩ := map_ok h
          cases hkp
          simp only [Bool.and_eq_true, beq_iff_eq] at hab
          obtain ⟨rfl, rfl⟩ := hab
          rw [adjName_ok hk']
          rfl
        · simp only [ite_eq_right hab, ite_true] at h
          cases h
      | false =>
        by_cases hab : (a == content && b == tag) = true
        · simp only [ite_eq_left hab, Bool.false_eq_true, ite_false] at h
          obtain ⟨k', hk', hkp⟩ := map_ok h
          cases hkp
          simp only [Bool.and_eq_true, beq_iff_eq] at hab
          obtain ⟨rfl, rfl⟩ := hab
          rw [adjName_ok hk']
          rfl
        · simp only [ite_eq_right hab, Bool.false_eq_true, ite_false] at h
          cases h
    | _ :: _ :: _ :: _, h => simp at h
  | _ => rw [hv] at h; simp [typeMismatch] at h

private theorem tagOf_adjWrap {tag content : String} {tagFirst : Bool} (htc : tag ≠ content) (k : String)
    (p : Option Value) : Value.tagOf tag (adjWrap tag content tagFirst (k, p)) = some k := by
  cases p with
  | none => simp [adjWrap, Value.tagOf, List.lookup]
  | some q => cases tagFirst <;> simp [adjWrap, Value.tagOf, List.lookup, beq_false_of_ne htc]

theorem adjRead_sound {tag content : String} {tagFirst : Bool} (htc : tag ≠ content)
    (views : List (String × (Value → Value))) (w : Value) (k : String) (p : Option Value)
    (h : adjRead tag content tagFirst w = .ok (k, p)) (_ : k ∈ views.map (·.1)) :
    Value.keepAdjacent tag content views w = adjWrap tag content tagFirst (k, p.map (seeTag views k)) := by
  have ho := adjRead_ok h
  have ht : Value.tagOf tag w = some k := by
    rw [← tagOf_only (keys := [tag, content]) (by simp) w, ho, tagOf_adjWrap htc]
  have hr : Value.repeats tag w = false := by
    rw [← repeats_only (keys := [tag, content]) (by simp) w, ho, repeats_adjWrap htc]
  unfold Value.keepAdjacent
  rw [hr, ite_eq_right Bool.false_ne_true]
  rw [ht, keepWith_pair, ho, seeTag_eq]
  cases p with
  | none => simp [adjWrap, see, List.lookup]
  | some q =>
    cases tagFirst <;>
      simp [adjWrap, see, List.lookup, beq_false_of_ne (Ne.symm htc), Option.bind]

theorem adjRead_of_view {tag content : String} {tagFirst : Bool} (htc : tag ≠ content)
    {views : List (String × (Value → Value))} {w : Value} {k : String} {q : Option Value}
    (h : Value.keepAdjacent tag content views w = adjWrap tag content tagFirst (k, q)) :
    ∃ p, adjRead tag content tagFirst w = .ok (k, p) ∧ p.map (seeTag views k) = q := by
  unfold Value.keepAdjacent at h
  by_cases hr : Value.repeats tag w = true
  · rw [ite_eq_left hr] at h
    subst h
    rw [repeats_adjWrap htc] at hr
    cases hr
  rw [ite_eq_right hr] at h
  rw [keepWith_pair] at h
  have hct : (content == tag) = false := beq_false_of_ne (Ne.symm htc)
  cases hv : only [tag, content] w with
  | table ms =>
    obtain ⟨ms⟩ := ms
    have ht : Value.tagOf tag w = Value.tagOf tag (only [tag, content] w) :=
      (tagOf_only (keys := [tag, content]) (by simp) w).symm
    rw [hv] at h ht
    have hks : ∀ m ∈ ms, m.1 = tag ∨ m.1 = content := by
      intro m hm
      have : m ∈ (match only [tag, content] w with | .table ⟨ms⟩ => ms | _ => []) := by rw [hv]; exact hm
      cases w with
      | table ns =>
        obtain ⟨ns⟩ := ns
        simp only [only, List.mem_filter, List.contains_cons, List.contains_nil, Bool.or_false,
          Bool.or_eq_true, beq_iff_eq] at this
        rcases this.2 with h | h
        · exact .inl h
        · exact .inr h
      | _ => simp [only] at hv
    match ms, h, hks, ht with
    | [(a, x)], h, hks, ht =>
      cases q with
      | none =>
        simp only [adjWrap, Value.table.injEq, Array.mk.injEq, List.map_cons, List.map_nil, List.cons.injEq,
          and_true, see, Prod.mk.injEq] at h
        obtain ⟨ha, hx⟩ := h
        rw [ha] at hv ht hx
        simp only [List.lookup, beq_self_eq_true, id] at hx
        subst hx
        refine ⟨none, ?_, rfl⟩
        unfold adjRead
        rw [hv]
        simp [adjName, Functor.map, Except.map]
      | some q0 =>
        cases tagFirst <;> simp [adjWrap] at h
    | [(a, x), (b, y)], h, hks, ht =>
      cases q with
      | none => simp [adjWrap] at h
      | some q0 =>
        cases tagFirst with
        | true =>
          simp only [adjWrap, ite_true, Value.table.injEq, Array.mk.injEq, List.map_cons, List.map_nil,
            List.cons.injEq, and_true, see, Prod.mk.injEq] at h
          obtain ⟨⟨ha, hx⟩, hb, hy⟩ := h
          rw [ha, hb] at hv ht
          rw [ha] at hx
          rw [hb] at hy
          simp only [List.lookup, beq_self_eq_true, id] at hx
          subst hx
          simp only [List.lookup, hct, beq_self_eq_true] at hy
          have htk : Value.tagOf tag w = some k := by rw [ht]; simp [Value.tagOf, List.lookup]
          rw [htk] at hy
          refine ⟨some y, ?_, ?_⟩
          · unfold adjRead
            rw [hv]
            simp [adjName, Functor.map, Except.map]
          · rw [← hy, seeTag_eq]
            rfl
        | false =>
          simp only [adjWrap, Bool.false_eq_true, ite_false, Value.table.injEq, Array.mk.injEq, List.map_cons,
            List.map_nil, List.cons.injEq, and_true, see, Prod.mk.injEq] at h
          obtain ⟨⟨ha, hx⟩, hb, hy⟩ := h
          rw [ha, hb] at hv ht
          rw [ha] at hx
          rw [hb] at hy
          simp only [List.lookup, beq_self_eq_true, id] at hy
          subst hy
          simp only [List.lookup, hct, beq_self_eq_true] at hx
          have htk : Value.tagOf tag w = some k := by
            rw [ht]; simp [Value.tagOf, List.lookup, beq_false_of_ne htc]
          rw [htk] at hx
          refine ⟨some x, ?_, ?_⟩
          · unfold adjRead
            rw [hv]
            simp [adjName, Functor.map, Except.map]
          · rw [← hx, seeTag_eq]
            rfl
    | [], h, _, _ => cases q <;> (try cases tagFirst) <;> simp [adjWrap] at h
    | _ :: _ :: _ :: _, h, _, _ => cases q <;> (try cases tagFirst) <;> simp [adjWrap] at h
  | _ => rw [hv] at h; cases q <;> (try cases tagFirst) <;> simp [adjWrap] at h

theorem keepAdjacent_partBelow {tag content : String} {views : List (String × (Value → Value))} {w : Value}
    (h : PartsBelow w.depth views) : (Value.keepAdjacent tag content views w).Part w := by
  unfold Value.keepAdjacent
  by_cases hr : Value.repeats tag w = true
  · rw [ite_eq_left hr]
    exact Value.Part.refl w
  rw [ite_eq_right hr]
  refine keepWith_partBelow (.cons (fun u _ => Value.Part.refl u) (.cons (fun u hu => ?_) .nil))
  cases ht : Value.tagOf tag w with
  | none => exact Value.Part.refl u
  | some k =>
    show ((List.lookup k views).getD id u).Part u
    cases hl : List.lookup k views with
    | none => exact Value.Part.refl u
    | some f => exact h.lookup hl u hu

theorem keepAdjacent_agree {tag content : String} {views views' : List (String × (Value → Value))} {w : Value}
    (h : Agree w.depth views views') : Value.keepAdjacent tag content views w = Value.keepAdjacent tag content views' w := by
  unfold Value.keepAdjacent
  by_cases hr : Value.repeats tag w = true
  · rw [ite_eq_left hr, ite_eq_left hr]
  rw [ite_eq_right hr, ite_eq_right hr]
  refine keepWith_agree (.cons (fun _ _ => rfl) (.cons (fun u hu => ?_) .nil))
  cases Value.tagOf tag w with
  | none => rfl
  | some k =>
    have hl := Agree.lookup (k := k) hu h
    show (List.lookup k views).getD id u = (List.lookup k views').getD id u
    revert hl
    cases List.lookup k views <;> cases List.lookup k views' <;> simp

theorem keeps_keepAdjacent (tag content : String) (views : List (String × (Value → Value))) :
    Keeps (Value.keepAdjacent tag content views) := fun w => by
  unfold Value.keepAdjacent
  by_cases hr : Value.repeats tag w = true
  · rw [ite_eq_left hr]
  · rw [ite_eq_right hr]
    exact keeps_keepWith _ w

theorem adjWrap_ne_null (tag content : String) (tagFirst : Bool) (t : String × Option Value) :
    adjWrap tag content tagFirst t ≠ .null := by
  obtain ⟨k, _ | p⟩ := t
  · nofun
  · cases tagFirst <;> nofun

theorem adjWrap_ne_boolean (tag content : String) (tagFirst : Bool) (t : String × Option Value) :
    adjWrap tag content tagFirst t ≠ .boolean true := by
  obtain ⟨k, _ | p⟩ := t
  · nofun
  · cases tagFirst <;> nofun

theorem valid_adjWrap_none {tag content : String} {tagFirst : Bool} {k : String} :
    (adjWrap tag content tagFirst (k, none)).Valid := rfl

theorem valid_adjWrap_some {tag content : String} {tagFirst : Bool} {k : String} {p : Value}
    (hs : keysIncrease (if tagFirst then [tag, content] else [content, tag]) = true) (hp : p.Valid) :
    (adjWrap tag content tagFirst (k, some p)).Valid := by
  cases tagFirst <;>
    simp_all [Value.Valid, adjWrap, Value.isValid, membersValid, keysIncrease, keysIncreaseFrom]

theorem depth_adjWrap_some {tag content : String} {tagFirst : Bool} {k : String} {v : Value} :
    Value.depth v < Value.depth (adjWrap tag content tagFirst (k, some v)) := by
  cases tagFirst <;> simp only [adjWrap, ite_true, Bool.false_eq_true, ite_false, Value.depth, membersDepth] <;> omega

theorem depth_adjWrap_array {tag content : String} {tagFirst : Bool} {k : String} {xs : List Value} {v : Value}
    (hmem : v ∈ xs) : Value.depth v < Value.depth (adjWrap tag content tagFirst (k, some (.array ⟨xs⟩))) := by
  have := depth_le_items hmem
  have := depth_adjWrap_some (tag := tag) (content := content) (tagFirst := tagFirst) (k := k) (v := .array ⟨xs⟩)
  simp only [Value.depth] at this
  omega

theorem depth_adjWrap_record {tag content : String} {tagFirst : Bool} {k : String} {schema : List (String × Bool)}
    {es : List (Option Value)} {v : Value} (hfit : Fits schema es) (hmem : some v ∈ es) :
    Value.depth v < Value.depth (adjWrap tag content tagFirst (k, some (record schema es))) :=
  Nat.lt_trans (depth_record hfit hmem) depth_adjWrap_some

private theorem ne_of_increase2 {a b : String} (h : keysIncrease [a, b] = true) : a ≠ b := by
  intro hab
  subst hab
  simp [keysIncrease, keysIncreaseFrom] at h
  exact Std.lt_irrefl h

theorem ne_of_adjacent {tag content : String} {tagFirst : Bool}
    (hs : keysIncrease (if tagFirst then [tag, content] else [content, tag]) = true) : tag ≠ content := by
  cases tagFirst
  · exact Ne.symm (ne_of_increase2 hs)
  · exact ne_of_increase2 hs

def intWrap : String × Option Value → Value
  | (_, some p) => p
  | (k, none) => .string k

def intRead (tag : String) (v : Value) : Except String (String × Option Value) :=
  if Value.repeats tag v then .error s!"key {pushString "" tag} repeated"
  else match Value.tagOf tag v with
  | some k => .ok (k, some v)
  | none => .error s!"missing key {pushString "" tag}, a constructor's name"

def decodeInternal {α : Type u} (tag : String) (alts : List (String × (Option Value → Except String α)))
    (v : Value) : Except String α :=
  decodeWith (intRead tag) alts v

def caseViews (cases : List (String × List (String × (Value → Value)))) : List (String × (Value → Value)) :=
  cases.map fun c => (c.1, Value.keepWith c.2)

theorem intRead_wrap {tag k : String} {p : Value} (hr : Value.repeats tag p = false) (h : Value.tagOf tag p = some k) :
    intRead tag (intWrap (k, some p)) = .ok (k, some p) := by
  simp [intWrap, intRead, hr, h]

private theorem lookup_caseViews (cases : List (String × List (String × (Value → Value)))) (k : String) :
    List.lookup k (caseViews cases) = (List.lookup k cases).map Value.keepWith := by
  induction cases with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨k', vs⟩ := c
    show List.lookup k ((k', Value.keepWith vs) :: caseViews cs) = (List.lookup k ((k', vs) :: cs)).map Value.keepWith
    cases h : (k == k') <;> simp [List.lookup, h, ih]

theorem intRead_sound {tag : String} (cases : List (String × List (String × (Value → Value)))) (w : Value) (k : String)
    (p : Option Value) (h : intRead tag w = .ok (k, p)) (hk : k ∈ (caseViews cases).map (·.1)) :
    Value.keepTagged tag cases w = intWrap (k, p.map (seeTag (caseViews cases) k)) := by
  unfold intRead at h
  by_cases hr : Value.repeats tag w = true
  · rw [ite_eq_left hr] at h
    cases h
  rw [ite_eq_right hr] at h
  cases ht : Value.tagOf tag w with
  | none => rw [ht] at h; cases h
  | some k' =>
    rw [ht] at h
    cases h
    have hk' : k ∈ cases.map (·.1) := by simpa [caseViews] using hk
    obtain ⟨vs, hvs⟩ := lookup_some_of_mem hk'
    simp only [Bool.not_eq_true] at hr
    simp [Value.keepTagged, hr, ht, hvs, intWrap, seeTag_eq, lookup_caseViews, Option.bind]

inductive TagCases (tag : String) : List (String × List (String × (Value → Value))) → Prop
  | nil : TagCases tag []
  | cons {k : String} {vs : List (String × (Value → Value))} {rest : List (String × List (String × (Value → Value)))} :
    List.lookup tag vs = some id → TagCases tag rest → TagCases tag ((k, vs) :: rest)

private theorem TagCases.lookup {tag : String} {k : String} {vs : List (String × (Value → Value))} :
    ∀ {cases : List (String × List (String × (Value → Value)))}, TagCases tag cases → List.lookup k cases = some vs →
      List.lookup tag vs = some id
  | _, .nil, h => by cases h
  | _, .cons (k := k') hv t, h => by
    by_cases hk : (k == k') = true
    · simp only [List.lookup, hk, Option.some.injEq] at h
      exact h ▸ hv
    · simp only [List.lookup, Bool.not_eq_true] at hk h
      simp only [hk] at h
      exact t.lookup h

private theorem lookup_filterMap_id {tag : String} {vs : List (String × (Value → Value))} (h : List.lookup tag vs = some id) :
    ∀ ms : List (String × Value),
      List.lookup tag (ms.filterMap fun (k, v) => (List.lookup k vs).map fun f => (k, f v)) = List.lookup tag ms
  | [] => rfl
  | (k, v) :: ms => by
    rw [List.filterMap_cons]
    by_cases hk : (tag == k) = true
    · have hkt : k = tag := (beq_iff_eq.mp hk).symm
      subst hkt
      simp [h, List.lookup]
    · cases hl : List.lookup k vs with
      | none =>
        simp only [hl, Option.map_none]
        rw [lookup_filterMap_id h ms]
        simp only [List.lookup, Bool.not_eq_true] at hk ⊢
        simp [hk]
      | some f =>
        simp only [hl, Option.map_some]
        simp only [Bool.not_eq_true] at hk
        simp only [List.lookup, hk]
        exact lookup_filterMap_id h ms

private theorem keepWith_tagOf {tag : String} {vs : List (String × (Value → Value))} (h : List.lookup tag vs = some id)
    (w : Value) : Value.tagOf tag (Value.keepWith vs w) = Value.tagOf tag w := by
  cases w with
  | table ms =>
    obtain ⟨ms⟩ := ms
    simp only [Value.keepWith, Value.tagOf, lookup_filterMap_id h ms]
  | _ => rfl

theorem intRead_of_view {tag : String} {cases : List (String × List (String × (Value → Value)))}
    (hc : TagCases tag cases) {w : Value} {k : String} {q : Value} (hrq : Value.repeats tag q = false)
    (htag : Value.tagOf tag q = some k)
    (hk : k ∈ cases.map (·.1)) (h : Value.keepTagged tag cases w = intWrap (k, some q)) :
    ∃ p, intRead tag w = .ok (k, p) ∧ p.map (seeTag (caseViews cases) k) = some q := by
  unfold Value.keepTagged at h
  by_cases hr : Value.repeats tag w = true
  · rw [ite_eq_left hr] at h
    simp only [intWrap] at h
    subst h
    rw [hrq] at hr
    cases hr
  rw [ite_eq_right hr] at h
  simp only [Bool.not_eq_true] at hr
  have hid : List.lookup tag (((Value.tagOf tag w).bind fun k => List.lookup k cases).getD [(tag, id)]) = some id := by
    cases ht : Value.tagOf tag w with
    | none => simp
    | some j =>
      cases hl : List.lookup j cases with
      | none => simp [Option.bind, hl]
      | some vs => simpa [Option.bind, hl] using hc.lookup hl
  have hw := keepWith_tagOf hid w
  rw [h] at hw
  simp only [intWrap] at hw
  rw [htag] at hw
  obtain ⟨vs, hvs⟩ := lookup_some_of_mem hk
  refine ⟨some w, by simp [intRead, hr, ← hw], ?_⟩
  simp only [Option.map_some, seeTag_eq, lookup_caseViews, hvs, Option.map_some, Option.getD_some]
  rw [← hw] at h
  simpa [Option.bind, hvs, intWrap] using h

inductive CasesBelow (n : Nat) : List (String × List (String × (Value → Value))) → Prop
  | nil : CasesBelow n []
  | cons {k : String} {vs : List (String × (Value → Value))} {rest : List (String × List (String × (Value → Value)))} :
    PartsBelow n vs → CasesBelow n rest → CasesBelow n ((k, vs) :: rest)

private theorem CasesBelow.lookup {n : Nat} {k : String} {vs : List (String × (Value → Value))} :
    ∀ {cases : List (String × List (String × (Value → Value)))}, CasesBelow n cases → List.lookup k cases = some vs →
      PartsBelow n vs
  | _, .nil, h => by cases h
  | _, .cons (k := k') hv t, h => by
    by_cases hk : (k == k') = true
    · simp only [List.lookup, hk, Option.some.injEq] at h
      exact h ▸ hv
    · simp only [List.lookup, Bool.not_eq_true] at hk h
      simp only [hk] at h
      exact t.lookup h

theorem keepTagged_partBelow {tag : String} {cases : List (String × List (String × (Value → Value)))} {w : Value}
    (h : CasesBelow w.depth cases) : (Value.keepTagged tag cases w).Part w := by
  unfold Value.keepTagged
  by_cases hr : Value.repeats tag w = true
  · rw [ite_eq_left hr]
    exact Value.Part.refl w
  rw [ite_eq_right hr]
  apply keepWith_partBelow
  cases ht : Value.tagOf tag w with
  | none => exact .cons (fun u _ => Value.Part.refl u) .nil
  | some j =>
    show PartsBelow w.depth ((List.lookup j cases).getD [(tag, id)])
    cases hl : List.lookup j cases with
    | none => exact .cons (fun u _ => Value.Part.refl u) .nil
    | some vs => exact h.lookup hl

inductive CasesAgree (n : Nat) :
    List (String × List (String × (Value → Value))) → List (String × List (String × (Value → Value))) → Prop
  | nil : CasesAgree n [] []
  | cons {k : String} {vs vs' : List (String × (Value → Value))}
      {rest rest' : List (String × List (String × (Value → Value)))} :
    Agree n vs vs' → CasesAgree n rest rest' → CasesAgree n ((k, vs) :: rest) ((k, vs') :: rest')

private theorem CasesAgree.lookup {n : Nat} {k : String} :
    ∀ {cases cases' : List (String × List (String × (Value → Value)))}, CasesAgree n cases cases' →
      (List.lookup k cases = none ∧ List.lookup k cases' = none) ∨
        ∃ vs vs', List.lookup k cases = some vs ∧ List.lookup k cases' = some vs' ∧ Agree n vs vs'
  | _, _, .nil => .inl ⟨rfl, rfl⟩
  | _, _, .cons (k := k') (vs := vs) (vs' := vs') ha t => by
    by_cases hk : (k == k') = true
    · exact .inr ⟨vs, vs', by simp [List.lookup, hk], by simp [List.lookup, hk], ha⟩
    · simp only [Bool.not_eq_true] at hk
      simp only [List.lookup, hk]
      exact t.lookup

theorem keepTagged_agree {tag : String} {cases cases' : List (String × List (String × (Value → Value)))} {w : Value}
    (h : CasesAgree w.depth cases cases') : Value.keepTagged tag cases w = Value.keepTagged tag cases' w := by
  unfold Value.keepTagged
  by_cases hr : Value.repeats tag w = true
  · rw [ite_eq_left hr, ite_eq_left hr]
  rw [ite_eq_right hr, ite_eq_right hr]
  cases Value.tagOf tag w with
  | none => rfl
  | some j =>
    rcases h.lookup (k := j) with ⟨h1, h2⟩ | ⟨vs, vs', h1, h2, ha⟩
    · simp [Option.bind, h1, h2]
    · simp only [Option.bind, h1, h2, Option.getD_some]
      exact keepWith_agree ha

theorem keeps_keepTagged (tag : String) (cases : List (String × List (String × (Value → Value)))) :
    Keeps (Value.keepTagged tag cases) := fun w => by
  unfold Value.keepTagged
  by_cases hr : Value.repeats tag w = true
  · rw [ite_eq_left hr]
  · rw [ite_eq_right hr]
    exact keeps_keepWith _ w

private theorem present_split {k : String} {v : Value} :
    ∀ {pre : List (String × Bool)} {epre : List (Option Value)} {post : List (String × Bool)}
      {epost : List (Option Value)}, pre.length = epre.length →
      present (pre ++ (k, false) :: post) (epre ++ some v :: epost) = present pre epre ++ (k, v) :: present post epost
  | [], [], _, _, _ => rfl
  | (_, _) :: pre, e :: epre, post, epost, h => by
    have h' : pre.length = epre.length := by simpa using h
    cases e with
    | none => simp only [List.cons_append, present]; exact present_split h'
    | some u => simp only [List.cons_append, present]; rw [present_split h']

private theorem lookup_present_absent {k : String} :
    ∀ {schema : List (String × Bool)} {es : List (Option Value)}, k ∉ schema.map (·.1) →
      List.lookup k (present schema es) = none
  | [], _, _ => rfl
  | (k', _) :: _, [], _ => rfl
  | (k', b) :: schema, e :: es, h => by
    have hk : k ≠ k' := fun hk => h (by simp [hk])
    have ht : k ∉ schema.map (·.1) := fun hm => h (by simp [hm])
    cases e with
    | none =>
      show List.lookup k (present schema es) = none
      exact lookup_present_absent ht
    | some u =>
      show List.lookup k ((k', u) :: present schema es) = none
      simp only [List.lookup, beq_false_of_ne hk]
      exact lookup_present_absent ht

private theorem lookup_record_split {k : String} {v : Value} {pre : List (String × Bool)} {epre : List (Option Value)}
    {post : List (String × Bool)} {epost : List (Option Value)} (hlen : pre.length = epre.length)
    (hk : k ∉ pre.map (·.1)) :
    List.lookup k (present (pre ++ (k, false) :: post) (epre ++ some v :: epost)) = some v := by
  rw [present_split hlen]
  induction pre generalizing epre with
  | nil => cases epre with
    | nil => simp [present]
    | cons _ _ => simp at hlen
  | cons p pre ih =>
    cases epre with
    | nil => simp at hlen
    | cons e epre =>
      have hk' : k ≠ p.1 := fun h => hk (by simp [h])
      have hrest : k ∉ pre.map (·.1) := fun h => hk (by simp [h])
      obtain ⟨k', b⟩ := p
      cases e with
      | none => exact ih (by simpa using hlen) hrest
      | some u =>
        simp only [present, List.cons_append, List.lookup, beq_false_of_ne hk']
        exact ih (by simpa using hlen) hrest

theorem tagOf_record {tag k : String} {pre : List (String × Bool)} {epre : List (Option Value)}
    {post : List (String × Bool)} {epost : List (Option Value)} (hlen : pre.length = epre.length)
    (hk : tag ∉ pre.map (·.1)) :
    Value.tagOf tag (record (pre ++ (tag, false) :: post) (epre ++ some (.string k) :: epost)) = some k := by
  simp only [record, Value.tagOf, lookup_record_split hlen hk]

private theorem countP_present_absent {k : String} :
    ∀ {schema : List (String × Bool)} {es : List (Option Value)}, k ∉ schema.map (·.1) →
      (present schema es).countP (·.1 == k) = 0
  | [], _, _ => rfl
  | (_, _) :: _, [], _ => rfl
  | (k', b) :: schema, e :: es, h => by
    have hk : k' ≠ k := fun hk => h (by simp [hk])
    have ht : k ∉ schema.map (·.1) := fun hm => h (by simp [hm])
    cases e with
    | none => exact countP_present_absent (schema := schema) (es := es) ht
    | some u =>
      show ((k', u) :: present schema es).countP (·.1 == k) = 0
      rw [List.countP_cons, countP_present_absent ht]
      simp [beq_false_of_ne hk]

theorem repeats_record {tag : String} {v : Value} {pre : List (String × Bool)} {epre : List (Option Value)}
    {post : List (String × Bool)} {epost : List (Option Value)} (hlen : pre.length = epre.length)
    (hk : tag ∉ pre.map (·.1)) (hk' : tag ∉ post.map (·.1)) :
    Value.repeats tag (record (pre ++ (tag, false) :: post) (epre ++ some v :: epost)) = false := by
  simp only [record, Value.repeats, present_split hlen, List.countP_append, List.countP_cons,
    countP_present_absent hk, countP_present_absent hk', beq_self_eq_true]
  decide

theorem hasKey_record_present {key : String} {v : Value} {pre : List (String × Bool)} {epre : List (Option Value)}
    {post : List (String × Bool)} {epost : List (Option Value)} (hlen : pre.length = epre.length)
    (hk : key ∉ pre.map (·.1)) :
    Value.hasKey key (record (pre ++ (key, false) :: post) (epre ++ some v :: epost)) = true := by
  simp only [record, Value.hasKey, lookup_record_split hlen hk, Option.isSome_some]

theorem hasKey_record_absent {key : String} {schema : List (String × Bool)} {es : List (Option Value)}
    (hk : key ∉ schema.map (·.1)) : Value.hasKey key (record schema es) = false := by
  simp only [record, Value.hasKey, lookup_present_absent hk, Option.isSome_none]

def onlyTag : List (String × (Value → Bool)) → Value → Option String
  | [], _ => none
  | (k, t) :: rest, w => if t w then (if rest.any (·.2 w) then none else some k) else onlyTag rest w

def untRead (tests : List (String × (Value → Bool))) (v : Value) : Except String (String × Option Value) :=
  match onlyTag tests v with
  | some k => .ok (k, some v)
  | none => typeMismatch "a value of exactly one of its constructors' shapes" v

def decodeUntagged {α : Type u} (tests : List (String × (Value → Bool)))
    (alts : List (String × (Option Value → Except String α))) (v : Value) : Except String α :=
  decodeWith (untRead tests) alts v

def ucases : List (String × (Value → Bool)) → List (String × (Value → Value)) → List ((Value → Bool) × (Value → Value))
  | (_, t) :: ts, (_, f) :: fs => (t, f) :: ucases ts fs
  | _, _ => []

theorem onlyTag_cons_true {k : String} {t : Value → Bool} {rest : List (String × (Value → Bool))} {w : Value}
    (h : t w = true) (hr : rest.any (·.2 w) = false) : onlyTag ((k, t) :: rest) w = some k := by
  simp [onlyTag, h, hr]

theorem onlyTag_cons_false {k : String} {t : Value → Bool} {rest : List (String × (Value → Bool))} {w : Value}
    (h : t w = false) : onlyTag ((k, t) :: rest) w = onlyTag rest w := by
  simp [onlyTag, h]

theorem any_nil_false (w : Value) : ([] : List (String × (Value → Bool))).any (·.2 w) = false := rfl

theorem any_cons_false {k : String} {t : Value → Bool} {rest : List (String × (Value → Bool))} {w : Value}
    (h : t w = false) (hr : rest.any (·.2 w) = false) : ((k, t) :: rest).any (·.2 w) = false := by
  simp [List.any_cons, h, hr]

private theorem onlyTag_mem : ∀ {tests : List (String × (Value → Bool))} {w : Value} {k : String},
    onlyTag tests w = some k → k ∈ tests.map (·.1)
  | [], _, _, h => by cases h
  | (k', t) :: rest, w, k, h => by
    by_cases ht : t w = true
    · by_cases hr : rest.any (·.2 w) = true
      · simp [onlyTag, ht, hr] at h
      · simp only [Bool.not_eq_true] at hr
        rw [onlyTag_cons_true ht hr] at h
        cases h
        exact List.mem_cons_self
    · rw [onlyTag_cons_false (by simpa using ht)] at h
      exact List.mem_cons_of_mem _ (onlyTag_mem h)

private theorem onlyTag_spec : ∀ {tests : List (String × (Value → Bool))} {w : Value} {j : String},
    onlyTag tests w = some j → ∀ p ∈ tests, p.2 w = true → p.1 = j
  | [], _, _, h, _, hp, _ => by cases hp
  | (k, t) :: rest, w, j, h, p, hp, hpw => by
    by_cases ht : t w = true
    · by_cases hr : rest.any (·.2 w) = true
      · simp [onlyTag, ht, hr] at h
      · simp only [Bool.not_eq_true] at hr
        rw [onlyTag_cons_true ht hr] at h
        cases h
        rcases List.mem_cons.mp hp with rfl | hm
        · rfl
        · exact absurd hpw (List.any_eq_false.mp hr p hm)
    · rw [onlyTag_cons_false (by simpa using ht)] at h
      rcases List.mem_cons.mp hp with rfl | hm
      · exact absurd hpw ht
      · exact onlyTag_spec h p hm hpw

private theorem onlyTag_test : ∀ {tests : List (String × (Value → Bool))} {w : Value} {j : String},
    onlyTag tests w = some j → ∃ t, (j, t) ∈ tests ∧ t w = true
  | [], _, _, h => by cases h
  | (k, t) :: rest, w, j, h => by
    by_cases ht : t w = true
    · by_cases hr : rest.any (·.2 w) = true
      · simp [onlyTag, ht, hr] at h
      · simp only [Bool.not_eq_true] at hr
        rw [onlyTag_cons_true ht hr] at h
        cases h
        exact ⟨t, List.mem_cons_self, ht⟩
    · rw [onlyTag_cons_false (by simpa using ht)] at h
      obtain ⟨t', hm, ht'⟩ := onlyTag_test h
      exact ⟨t', List.mem_cons_of_mem _ hm, ht'⟩

theorem untRead_wrap {tests : List (String × (Value → Bool))} {k : String} {p : Value}
    (h : onlyTag tests p = some k) : untRead tests (intWrap (k, some p)) = .ok (k, some p) := by
  simp [intWrap, untRead, h]

private theorem keepUnique_cons_true {t : Value → Bool} {f : Value → Value} {cs : List ((Value → Bool) × (Value → Value))}
    {w : Value} (h : t w = true) :
    Value.keepUnique ((t, f) :: cs) w = if (cs.filter (·.1 w)).isEmpty then f w else w := by
  unfold Value.keepUnique
  rw [List.filter_cons, ite_eq_left h]
  cases hc : cs.filter (·.1 w) with
  | nil => rfl
  | cons c cs' => rfl

private theorem keepUnique_cons_false {t : Value → Bool} {f : Value → Value} {cs : List ((Value → Bool) × (Value → Value))}
    {w : Value} (h : t w = false) : Value.keepUnique ((t, f) :: cs) w = Value.keepUnique cs w := by
  unfold Value.keepUnique
  rw [List.filter_cons, ite_eq_right (by simp [h])]

private theorem filter_ucases_isEmpty : ∀ {tests : List (String × (Value → Bool))} {views : List (String × (Value → Value))}
    {w : Value}, tests.map (·.1) = views.map (·.1) →
      ((ucases tests views).filter (·.1 w)).isEmpty = !tests.any (·.2 w)
  | [], [], _, _ => rfl
  | [], _ :: _, _, hk => by simp at hk
  | _ :: _, [], _, hk => by simp at hk
  | (k1, t) :: ts, (k2, f) :: fs, w, hk => by
    simp only [List.map_cons, List.cons.injEq] at hk
    simp only [ucases, List.filter_cons, List.any_cons]
    by_cases ht : t w = true
    · simp [ht]
    · simp only [Bool.not_eq_true] at ht
      simp only [ht, Bool.false_eq_true, ite_false, Bool.false_or]
      exact filter_ucases_isEmpty hk.2

private theorem keepUnique_ucases : ∀ {tests : List (String × (Value → Bool))} {views : List (String × (Value → Value))}
    {w : Value} {k : String}, tests.map (·.1) = views.map (·.1) → (views.map (·.1)).Nodup →
    onlyTag tests w = some k → Value.keepUnique (ucases tests views) w = seeTag views k w
  | [], _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, hk, _, _ => by simp at hk
  | (k1, t) :: ts, (k2, f) :: fs, w, k, hk, hnd, h => by
    simp only [List.map_cons, List.cons.injEq] at hk
    obtain ⟨rfl, hk⟩ := hk
    simp only [ucases]
    by_cases ht : t w = true
    · by_cases hr : ts.any (·.2 w) = true
      · simp [onlyTag, ht, hr] at h
      · simp only [Bool.not_eq_true] at hr
        rw [onlyTag_cons_true ht hr] at h
        cases h
        rw [keepUnique_cons_true ht, filter_ucases_isEmpty hk, hr]
        simp [seeTag]
    · simp only [Bool.not_eq_true] at ht
      rw [onlyTag_cons_false ht] at h
      rw [keepUnique_cons_false ht]
      have hne : k ≠ k1 := by
        intro he
        rw [List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (he ▸ hk ▸ onlyTag_mem h)
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [keepUnique_ucases hk hnd.2 h]
      simp only [seeTag, lookup_cons_ne hne]

private theorem keepUnique_none : ∀ {tests : List (String × (Value → Bool))} {views : List (String × (Value → Value))}
    {w : Value}, tests.map (·.1) = views.map (·.1) → onlyTag tests w = none →
    Value.keepUnique (ucases tests views) w = w
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hk, _ => by simp at hk
  | _ :: _, [], _, hk, _ => by simp at hk
  | (k1, t) :: ts, (k2, f) :: fs, w, hk, h => by
    simp only [List.map_cons, List.cons.injEq] at hk
    simp only [ucases]
    by_cases ht : t w = true
    · rw [keepUnique_cons_true ht, filter_ucases_isEmpty hk.2]
      by_cases hr : ts.any (·.2 w) = true
      · simp [hr]
      · simp only [Bool.not_eq_true] at hr
        rw [onlyTag_cons_true ht hr] at h
        cases h
    · simp only [Bool.not_eq_true] at ht
      rw [onlyTag_cons_false ht] at h
      rw [keepUnique_cons_false ht]
      exact keepUnique_none hk.2 h

inductive UTests : List (String × (Value → Bool)) → List (String × (Value → Value)) → Prop
  | nil : UTests [] []
  | cons {k : String} {t : Value → Bool} {f : Value → Value} {tests : List (String × (Value → Bool))}
      {views : List (String × (Value → Value))} :
    (∀ v w : Value, v.Part w → t v = true → t w = true) → (∀ w, t w = true → t (f w) = true) →
      (∀ w, (f w).Part w) → UTests tests views → UTests ((k, t) :: tests) ((k, f) :: views)

private theorem UTests.keys : ∀ {tests : List (String × (Value → Bool))} {views : List (String × (Value → Value))},
    UTests tests views → tests.map (·.1) = views.map (·.1)
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ t => by rw [List.map_cons, List.map_cons, t.keys]

private theorem UTests.part : ∀ {tests : List (String × (Value → Bool))} {views : List (String × (Value → Value))},
    UTests tests views → ∀ (k : String) (w : Value), (seeTag views k w).Part w
  | _, _, .nil, _, w => Value.Part.refl w
  | _, _, .cons (k := k') _ _ hp t, k, w => by
    by_cases hk : k = k'
    · subst hk
      simp only [seeTag, lookup_cons_self]
      exact hp w
    · simp only [seeTag, lookup_cons_ne hk]
      exact t.part k w

private theorem UTests.mono : ∀ {tests : List (String × (Value → Bool))} {views : List (String × (Value → Value))},
    UTests tests views → ∀ p ∈ tests, ∀ v w : Value, v.Part w → p.2 v = true → p.2 w = true
  | _, _, .nil, _, hp => by cases hp
  | _, _, .cons hm _ _ t, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hm
    · exact t.mono p hp

private theorem onlyTag_of_unique : ∀ {tests : List (String × (Value → Bool))} {w : Value} {j : String},
    (tests.map (·.1)).Nodup → (∃ t, (j, t) ∈ tests ∧ t w = true) → (∀ p ∈ tests, p.2 w = true → p.1 = j) →
      onlyTag tests w = some j
  | [], _, _, _, ⟨_, h, _⟩, _ => by cases h
  | (k, t) :: rest, w, j, hnd, ⟨t', hm, ht'⟩, hu => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases ht : t w = true
    · have hk : k = j := hu (k, t) List.mem_cons_self ht
      subst hk
      refine onlyTag_cons_true ht (List.any_eq_false.mpr fun p hp hpw => ?_)
      have hpk : p.1 = k := hu p (List.mem_cons_of_mem _ hp) hpw
      have hmem : p.1 ∈ rest.map (·.1) := List.mem_map.mpr ⟨p, hp, rfl⟩
      exact hnd.1 (hpk ▸ hmem)
    · simp only [Bool.not_eq_true] at ht
      rw [onlyTag_cons_false ht]
      refine onlyTag_of_unique hnd.2 ⟨t', ?_, ht'⟩ fun p hp hpw => hu p (List.mem_cons_of_mem _ hp) hpw
      rcases List.mem_cons.mp hm with he | hm
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [ht] at ht'
        cases ht'
      · exact hm

private theorem UTests.keep : ∀ {tests : List (String × (Value → Bool))} {views : List (String × (Value → Value))},
    UTests tests views → (views.map (·.1)).Nodup → ∀ {j : String} {t : Value → Bool} {w : Value}, (j, t) ∈ tests →
      t w = true → t (seeTag views j w) = true
  | _, _, .nil, _, _, _, _, hm, _ => by cases hm
  | _, _, .cons (k := k) (t := t0) (f := f0) (tests := ts) (views := vs) _ hkeep _ rest, hnd, j, t, w, hm, ht => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hjk : j = k
    · subst hjk
      rcases List.mem_cons.mp hm with he | hm'
      · simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he
        simp only [seeTag, lookup_cons_self]
        exact hkeep w ht
      · have hmem : j ∈ ts.map (·.1) := List.mem_map.mpr ⟨(j, t), hm', rfl⟩
        exact absurd (rest.keys ▸ hmem) hnd.1
    · rcases List.mem_cons.mp hm with he | hm'
      · simp only [Prod.mk.injEq] at he
        exact absurd he.1 hjk
      · simp only [seeTag, lookup_cons_ne hjk]
        exact rest.keep hnd.2 hm' ht

private theorem onlyTag_preserve {tests : List (String × (Value → Bool))} {views : List (String × (Value → Value))}
    (hu : UTests tests views) (hnd : (views.map (·.1)).Nodup) {w : Value} {j : String}
    (h : onlyTag tests w = some j) : onlyTag tests (seeTag views j w) = some j := by
  obtain ⟨t, hm, ht⟩ := onlyTag_test h
  refine onlyTag_of_unique (hu.keys ▸ hnd) ⟨t, hm, hu.keep hnd hm ht⟩ fun p hp hpw => ?_
  exact onlyTag_spec h p hp (hu.mono p hp _ w (hu.part j w) hpw)

theorem untRead_sound {tests : List (String × (Value → Bool))} {views : List (String × (Value → Value))}
    (hu : UTests tests views) (hnd : (views.map (·.1)).Nodup) (w : Value) (k : String) (p : Option Value)
    (h : untRead tests w = .ok (k, p)) (_ : k ∈ views.map (·.1)) :
    Value.keepUnique (ucases tests views) w = intWrap (k, p.map (seeTag views k)) := by
  unfold untRead at h
  cases hf : onlyTag tests w with
  | none => rw [hf] at h; simp [typeMismatch] at h
  | some k' =>
    rw [hf] at h
    cases h
    rw [keepUnique_ucases hu.keys hnd hf]
    rfl

theorem untRead_of_view {tests : List (String × (Value → Bool))} {views : List (String × (Value → Value))}
    (hu : UTests tests views) (hnd : (views.map (·.1)).Nodup) {w : Value} {k : String} {q : Value}
    (hq : onlyTag tests q = some k) (h : Value.keepUnique (ucases tests views) w = intWrap (k, some q)) :
    ∃ p, untRead tests w = .ok (k, p) ∧ p.map (seeTag views k) = some q := by
  simp only [intWrap] at h
  cases hf : onlyTag tests w with
  | none =>
    rw [keepUnique_none hu.keys hf] at h
    subst h
    rw [hf] at hq
    cases hq
  | some j =>
    rw [keepUnique_ucases hu.keys hnd hf] at h
    have hj := onlyTag_preserve hu hnd hf
    rw [h, hq] at hj
    cases hj
    exact ⟨some w, by simp [untRead, hf], by rw [Option.map_some, h]⟩

theorem keepUnique_part {tests : List (String × (Value → Bool))} {views : List (String × (Value → Value))}
    (hu : UTests tests views) (hnd : (views.map (·.1)).Nodup) (w : Value) :
    (Value.keepUnique (ucases tests views) w).Part w := by
  cases hf : onlyTag tests w with
  | none => rw [keepUnique_none hu.keys hf]; exact Value.Part.refl w
  | some j => rw [keepUnique_ucases hu.keys hnd hf]; exact hu.part j w

theorem keeps_keepUnique {tests : List (String × (Value → Bool))} {views : List (String × (Value → Value))}
    (hu : UTests tests views) (hnd : (views.map (·.1)).Nodup) : Keeps (Value.keepUnique (ucases tests views)) :=
  fun w => (keepUnique_part hu hnd w).null_iff

private theorem part_kind_eq : ∀ {v w : Value}, v.Part w → v.kind = w.kind
  | _, _, .null => rfl
  | _, _, .string _ => rfl
  | _, _, .integer _ => rfl
  | _, _, .decimal _ => rfl
  | _, _, .boolean _ => rfl
  | _, _, .array _ => rfl
  | _, _, .table _ => rfl

theorem kindIs_mono (K : Value.Kind) (v w : Value) (h : v.Part w) (hv : Value.kindIs K v = true) :
    Value.kindIs K w = true := by
  simpa [Value.kindIs, part_kind_eq h] using hv

theorem kindIs_keep (K : Value.Kind) {f : Value → Value} (hf : ∀ w, (f w).Part w) (w : Value)
    (h : Value.kindIs K w = true) : Value.kindIs K (f w) = true := by
  simpa [Value.kindIs, part_kind_eq (hf w)] using h

theorem kindIs_true {K : Value.Kind} {v : Value} (h : v.kind = K) : Value.kindIs K v = true := by
  simp [Value.kindIs, h]

theorem kindIs_false {K K' : Value.Kind} {v : Value} (h : v.kind = K) (hne : K' ≠ K) : Value.kindIs K' v = false := by
  simp [Value.kindIs, h, Ne.symm hne]

theorem hasKey_of_kind {key : String} {v : Value} {K : Value.Kind} (h : v.kind = K) (hK : K ≠ .table) :
    Value.hasKey key v = false := by
  cases v <;> simp_all [Value.kind, Value.hasKey]

private theorem lookup_members_part {key : String} : ∀ {ms ns : List (String × Value)}, MembersPart ms ns →
    (List.lookup key ms).isSome = true → (List.lookup key ns).isSome = true
  | _, _, .nil, h => h
  | _, _, .keep (k := k) _ t, h => by
    by_cases hk : (key == k) = true
    · simp [List.lookup, hk]
    · simp only [Bool.not_eq_true] at hk
      simp only [List.lookup, hk] at h ⊢
      exact lookup_members_part t h
  | _, _, .drop (m := m) t, h => by
    obtain ⟨k, v⟩ := m
    by_cases hk : (key == k) = true
    · simp [List.lookup, hk]
    · simp only [Bool.not_eq_true] at hk
      simp only [List.lookup, hk]
      exact lookup_members_part t h

theorem hasKey_mono (key : String) (v w : Value) (h : v.Part w) (hv : Value.hasKey key v = true) :
    Value.hasKey key w = true := by
  cases h with
  | table hm => exact lookup_members_part hm hv
  | _ => simp [Value.hasKey] at hv

private theorem lookup_filterMap_some {key : String} {vs : List (String × (Value → Value))}
    (hk : (List.lookup key vs).isSome = true) : ∀ ms : List (String × Value),
      (List.lookup key ms).isSome = true →
        (List.lookup key (ms.filterMap fun (k, v) => (List.lookup k vs).map fun f => (k, f v))).isSome = true
  | [], h => h
  | (k, v) :: ms, h => by
    rw [List.filterMap_cons]
    by_cases hkk : (key == k) = true
    · have hkt : k = key := (beq_iff_eq.mp hkk).symm
      subst hkt
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hk
      simp [hg]
    · simp only [Bool.not_eq_true] at hkk
      simp only [List.lookup, hkk] at h
      cases hl : List.lookup k vs with
      | none =>
        simp only [hl, Option.map_none]
        exact lookup_filterMap_some hk ms h
      | some g =>
        simp only [hl, Option.map_some, List.lookup, hkk]
        exact lookup_filterMap_some hk ms h

theorem hasKey_keepWith {key : String} {vs : List (String × (Value → Value))} (hk : (List.lookup key vs).isSome = true)
    (w : Value) (h : Value.hasKey key w = true) : Value.hasKey key (Value.keepWith vs w) = true := by
  cases w with
  | table ms =>
    obtain ⟨ms⟩ := ms
    exact lookup_filterMap_some hk ms h
  | _ => simp [Value.hasKey] at h

theorem ne_null_of_kind {v : Value} {K : Value.Kind} (h : v.kind = K) (hK : K ≠ .null) : v ≠ .null := by
  intro hv
  subst hv
  exact hK h.symm

class Kinded (α : Type u) [ToValue α] where
  kind : Value.Kind
  toValue_kind : ∀ a : α, (toValue a).kind = kind

instance : Kinded String := ⟨.string, fun _ => rfl⟩
instance : Kinded Bool := ⟨.boolean, fun _ => rfl⟩
instance : Kinded Int := ⟨.integer, fun _ => rfl⟩
instance : Kinded Nat := ⟨.integer, fun _ => rfl⟩
instance : Kinded UInt8 := ⟨.integer, fun _ => rfl⟩
instance : Kinded UInt16 := ⟨.integer, fun _ => rfl⟩
instance : Kinded UInt32 := ⟨.integer, fun _ => rfl⟩
instance : Kinded UInt64 := ⟨.integer, fun _ => rfl⟩
instance : Kinded Int8 := ⟨.integer, fun _ => rfl⟩
instance : Kinded Int16 := ⟨.integer, fun _ => rfl⟩
instance : Kinded Int32 := ⟨.integer, fun _ => rfl⟩
instance : Kinded Int64 := ⟨.integer, fun _ => rfl⟩
instance : Kinded Decimal := ⟨.decimal, fun _ => rfl⟩
instance : Kinded FiniteFloat := ⟨.decimal, fun _ => rfl⟩
instance : Kinded Char := ⟨.string, fun _ => rfl⟩
instance {α : Type u} [ToValue α] : Kinded (Array α) := ⟨.array, fun _ => rfl⟩
instance {α : Type u} [ToValue α] : Kinded (List α) := ⟨.array, fun _ => rfl⟩
instance {α β : Type u} [ToValue α] [ToValue β] : Kinded (α × β) := ⟨.array, fun _ => rfl⟩
instance {α : Type u} [ToValue α] : Kinded (Std.ExtTreeMap String α) := ⟨.table, fun _ => rfl⟩

theorem kind_record {schema : List (String × Bool)} {es : List (Option Value)} : (record schema es).kind = .table := rfl

theorem kind_array {xs : List Value} : (Value.array ⟨xs⟩).kind = .array := rfl

def Covers (x : Value) (f : Value → Value) : Prop := ∀ u : Value, x.Part u → x.Part (f u)

theorem covers_id (x : Value) : Covers x id := fun _ h => h

theorem covers_view {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] (a : α) :
    Covers (toValue a) (FromValue.view (α := α)) := fun u h => LawfulValue.view_max a u h

private theorem lookup_of_mem' {β : Type u} : ∀ {l : List (String × β)} {k : String} {b : β},
    (l.map (·.1)).Nodup → (k, b) ∈ l → List.lookup k l = some b
  | (k', b') :: l, k, b, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with he | hm
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp [List.lookup]
    · have hne : k ≠ k' := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨(k, b), hm, rfl⟩)
      simp only [List.lookup, beq_false_of_ne hne]
      exact lookup_of_mem' hnd.2 hm

private theorem filterMap_covers {views : List (String × (Value → Value))} : ∀ {ms ns : List (String × Value)},
    MembersPart ms ns → (∀ m ∈ ms, ∃ f, List.lookup m.1 views = some f ∧ Covers m.2 f) →
      MembersPart ms (ns.filterMap fun (k, v) => (List.lookup k views).map fun f => (k, f v))
  | _, _, .nil, _ => .nil
  | _, _, .keep (k := k) (v := v) (w := w) h t, hc => by
    obtain ⟨f, hf, hcv⟩ := hc (k, v) List.mem_cons_self
    simp only [List.filterMap_cons, hf, Option.map_some]
    exact .keep (hcv w h) (filterMap_covers t fun m hm => hc m (List.mem_cons_of_mem _ hm))
  | _, _, .drop (m := m) t, hc => by
    obtain ⟨k', w⟩ := m
    cases hl : List.lookup k' views with
    | none =>
      simp only [List.filterMap_cons, hl, Option.map_none]
      exact filterMap_covers t hc
    | some f =>
      simp only [List.filterMap_cons, hl, Option.map_some]
      exact .drop (filterMap_covers t hc)

theorem keepWith_covers {views : List (String × (Value → Value))} {ms : List (String × Value)}
    (hc : ∀ m ∈ ms, ∃ f, List.lookup m.1 views = some f ∧ Covers m.2 f) :
    Covers (.table ⟨ms⟩) (Value.keepWith views) := by
  intro u h
  cases h with
  | table hp => exact .table (filterMap_covers hp hc)

inductive CoverSlots : List (String × Bool) → List (String × (Value → Value)) → List (Option Value) → Prop
  | nil : CoverSlots [] [] []
  | cons {k : String} {o : Bool} {f : Value → Value} {e : Option Value} {schema : List (String × Bool)}
      {vs : List (String × (Value → Value))} {es : List (Option Value)} :
    (∀ x, e = some x → Covers x f) → CoverSlots schema vs es → CoverSlots ((k, o) :: schema) ((k, f) :: vs) (e :: es)

private theorem mem_keys_present : ∀ {schema : List (String × Bool)} {es : List (Option Value)} {m : String × Value},
    m ∈ present schema es → m.1 ∈ schema.map (·.1)
  | [], _, _, h => by simp [present] at h
  | (_, _) :: _, [], _, h => by simp [present] at h
  | (k, _) :: schema, none :: es, m, h => List.mem_cons_of_mem _ (mem_keys_present (schema := schema) (es := es) h)
  | (k, _) :: schema, some v :: es, m, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_keys_present hm)

private theorem coverSlots_present {schema : List (String × Bool)} {views : List (String × (Value → Value))}
    {es : List (Option Value)} (hnd : (schema.map (·.1)).Nodup) (h : CoverSlots schema views es) :
    ∀ m ∈ present schema es, ∃ f, List.lookup m.1 views = some f ∧ Covers m.2 f := by
  revert hnd
  induction h with
  | nil => intro _ m hm; simp [present] at hm
  | cons he t ih =>
    rename_i k o f e schema vs es
    intro hnd m hm
    rw [List.map_cons, List.nodup_cons] at hnd
    have rest : ∀ m ∈ present schema es, ∃ g, List.lookup m.1 ((k, f) :: vs) = some g ∧ Covers m.2 g := by
      intro m hm'
      obtain ⟨g, hg, hcg⟩ := ih hnd.2 m hm'
      have hne : m.1 ≠ k := fun h => hnd.1 (h ▸ mem_keys_present hm')
      exact ⟨g, by rw [lookup_cons_ne hne]; exact hg, hcg⟩
    cases e with
    | none => exact rest m hm
    | some x =>
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨f, lookup_cons_self, he x rfl⟩
      · exact rest m hm'

theorem record_covers {schema : List (String × Bool)} {views : List (String × (Value → Value))}
    {es : List (Option Value)} (hnd : (schema.map (·.1)).Nodup) (h : CoverSlots schema views es) :
    Covers (record schema es) (Value.keepWith views) :=
  keepWith_covers (coverSlots_present hnd h)

theorem coverEntry_some {x : Value} {f : Value → Value} (h : Covers x f) : ∀ y, some x = some y → Covers y f :=
  fun _ hy => by cases hy; exact h

theorem coverEntry_map {β : Type u} {enc : β → Value} {f : Value → Value} {o : Option β}
    (h : ∀ b, o = some b → Covers (enc b) f) : ∀ y, o.map enc = some y → Covers y f := fun y hy => by
  cases o with
  | none => cases hy
  | some b =>
    cases hy
    exact h b rfl

theorem coverEntry_none {f : Value → Value} : ∀ y, (none : Option Value) = some y → Covers y f :=
  fun _ hy => by cases hy

inductive CoverItems : List (String × (Value → Value)) → List Value → Prop
  | nil : CoverItems [] []
  | cons {k : String} {f : Value → Value} {x : Value} {vs : List (String × (Value → Value))} {xs : List Value} :
    Covers x f → CoverItems vs xs → CoverItems ((k, f) :: vs) (x :: xs)

private theorem mapItems_covers : ∀ {views : List (String × (Value → Value))} {xs ys : List Value},
    CoverItems views xs → ItemsPart xs ys → ItemsPart xs (mapItems views ys)
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hc t, .cons hp t' => .cons (hc _ hp) (mapItems_covers t t')

theorem items_covers {views : List (String × (Value → Value))} {xs : List Value} (h : CoverItems views xs) :
    Covers (.array ⟨xs⟩) (itemsView views) := by
  intro u hu
  cases hu with
  | array hp => exact .array (mapItems_covers h hp)

theorem ofTag_covers {views : List (String × (Value → Value))} {k : String} {f : Value → Value} {p : Option Value}
    (hnd : (views.map (·.1)).Nodup) (hm : (k, f) ∈ views) (hp : ∀ x, p = some x → Covers x f) :
    Covers (ofTag (k, p)) (Value.keepWith views) := by
  cases p with
  | none =>
    intro u hu
    cases hu
    exact .string k
  | some x =>
    exact keepWith_covers fun m hm' => by
      simp only [List.mem_singleton] at hm'
      subst hm'
      exact ⟨f, lookup_of_mem hnd hm, hp x rfl⟩

private theorem countP_pos_of_part : ∀ {ms ns : List (String × Value)} {k : String} {v : Value},
    MembersPart ms ns → List.lookup k ms = some v → 0 < ns.countP (·.1 == k)
  | _, _, _, _, .nil, h => by cases h
  | _, _, k, v, .keep (k := k') t' t, h => by
    rw [List.countP_cons]
    by_cases hk : (k == k') = true
    · have : (k' == k) = true := beq_iff_eq.mpr (beq_iff_eq.mp hk).symm
      simp [this]
    · simp only [Bool.not_eq_true] at hk
      simp only [List.lookup, hk] at h
      have := countP_pos_of_part t h
      omega
  | _, _, _, _, .drop t, h => by
    rw [List.countP_cons]
    have := countP_pos_of_part t h
    omega

private theorem lookup_part_unique : ∀ {ms ns : List (String × Value)} {k : String} {v : Value},
    MembersPart ms ns → List.lookup k ms = some v → ns.countP (·.1 == k) ≤ 1 →
      ∃ v', List.lookup k ns = some v' ∧ v.Part v'
  | _, _, _, _, .nil, h, _ => by cases h
  | _, _, k, v, .keep (k := k') (v := a) (w := b) hab t, h, hc => by
    by_cases hk : (k == k') = true
    · simp only [List.lookup, hk, Option.some.injEq] at h
      subst h
      exact ⟨b, by simp [List.lookup, hk], hab⟩
    · simp only [Bool.not_eq_true] at hk
      simp only [List.lookup, hk] at h
      have hk' : (k' == k) = false := beq_false_of_ne fun he => by subst he; simp at hk
      rw [List.countP_cons] at hc
      simp only [hk', Bool.false_eq_true, ite_false, Nat.add_zero] at hc
      obtain ⟨v', hv', hp⟩ := lookup_part_unique t h hc
      exact ⟨v', by simp only [List.lookup, hk]; exact hv', hp⟩
  | _, _, k, v, .drop (m := m) t, h, hc => by
    obtain ⟨k', y⟩ := m
    by_cases hk : (k == k') = true
    · have hpos := countP_pos_of_part t h
      have hk' : (k' == k) = true := beq_iff_eq.mpr (beq_iff_eq.mp hk).symm
      rw [List.countP_cons] at hc
      simp only [hk', ite_true] at hc
      omega
    · simp only [Bool.not_eq_true] at hk
      have hk' : (k' == k) = false := beq_false_of_ne fun he => by subst he; simp at hk
      rw [List.countP_cons] at hc
      simp only [hk', Bool.false_eq_true, ite_false, Nat.add_zero] at hc
      obtain ⟨v', hv', hp⟩ := lookup_part_unique t h hc
      exact ⟨v', by simp only [List.lookup, hk]; exact hv', hp⟩

theorem tagOf_of_part {tag c : String} {x u : Value} (h : x.Part u) (ht : Value.tagOf tag x = some c)
    (hr : Value.repeats tag u = false) : Value.tagOf tag u = some c := by
  cases h with
  | table hp =>
    rename_i ms ns
    simp only [Value.tagOf] at ht
    cases hl : List.lookup tag ms with
    | none => rw [hl] at ht; cases ht
    | some v =>
      rw [hl] at ht
      have hc : ns.countP (·.1 == tag) ≤ 1 := by
        simp only [Value.repeats, decide_eq_false_iff_not, Nat.not_lt] at hr
        exact hr
      obtain ⟨v', hv', hp'⟩ := lookup_part_unique hp hl hc
      cases v with
      | string s =>
        simp only [Option.some.injEq] at ht
        subst ht
        cases hp'
        simp only [Value.tagOf, hv']
      | _ => cases ht
  | _ => cases ht

theorem keepTagged_covers {tag c : String} {cases : List (String × List (String × (Value → Value)))}
    {cvs : List (String × (Value → Value))} {x : Value} (hnd : (cases.map (·.1)).Nodup) (hm : (c, cvs) ∈ cases)
    (ht : Value.tagOf tag x = some c) (hcov : Covers x (Value.keepWith cvs)) :
    Covers x (Value.keepTagged tag cases) := by
  intro u hu
  unfold Value.keepTagged
  by_cases hr : Value.repeats tag u = true
  · rw [ite_eq_left hr]
    exact hu
  · rw [ite_eq_right hr]
    simp only [Bool.not_eq_true] at hr
    rw [tagOf_of_part hu ht hr]
    simp only [Option.bind, lookup_of_mem' hnd hm, Option.getD_some]
    exact hcov u hu

theorem keepAdjacent_covers {tag content : String} {tagFirst : Bool} (htc : tag ≠ content)
    {views : List (String × (Value → Value))} {k : String} {f : Value → Value} {p : Option Value}
    (hnd : (views.map (·.1)).Nodup) (hm : (k, f) ∈ views) (hp : ∀ x, p = some x → Covers x f) :
    Covers (adjWrap tag content tagFirst (k, p)) (Value.keepAdjacent tag content views) := by
  intro u hu
  unfold Value.keepAdjacent
  by_cases hr : Value.repeats tag u = true
  · rw [ite_eq_left hr]
    exact hu
  · rw [ite_eq_right hr]
    simp only [Bool.not_eq_true] at hr
    rw [tagOf_of_part hu (tagOf_adjWrap htc k p) hr]
    simp only [Option.bind, lookup_of_mem hnd hm, Option.getD_some]
    have htag : List.lookup tag [(tag, (id : Value → Value)), (content, f)] = some id := by simp [List.lookup]
    have hcont : List.lookup content [(tag, (id : Value → Value)), (content, f)] = some f := by
      simp [List.lookup, beq_false_of_ne (Ne.symm htc)]
    cases p with
    | none =>
      refine keepWith_covers (fun m hm' => ?_) u hu
      simp only [List.mem_singleton] at hm'
      subst hm'
      exact ⟨id, htag, covers_id _⟩
    | some x =>
      cases tagFirst with
      | true =>
        refine keepWith_covers (fun m hm' => ?_) u hu
        rcases List.mem_cons.mp hm' with rfl | hm'
        · exact ⟨id, htag, covers_id _⟩
        · simp only [List.mem_singleton] at hm'
          subst hm'
          exact ⟨f, hcont, hp x rfl⟩
      | false =>
        refine keepWith_covers (fun m hm' => ?_) u hu
        rcases List.mem_cons.mp hm' with rfl | hm'
        · exact ⟨f, hcont, hp x rfl⟩
        · simp only [List.mem_singleton] at hm'
          subst hm'
          exact ⟨id, htag, covers_id _⟩

theorem keepUnique_covers {tests : List (String × (Value → Bool))} {views : List (String × (Value → Value))}
    (hu : UTests tests views) (hnd : (views.map (·.1)).Nodup) {c : String} {x : Value} {f : Value → Value}
    (hx : onlyTag tests x = some c) (hm : (c, f) ∈ views) (hcov : Covers x f) :
    Covers x (Value.keepUnique (ucases tests views)) := by
  intro u hpu
  cases hf : onlyTag tests u with
  | none =>
    rw [keepUnique_none hu.keys hf]
    exact hpu
  | some j =>
    rw [keepUnique_ucases hu.keys hnd hf]
    obtain ⟨t, hmt, ht⟩ := onlyTag_test hx
    have hj : c = j := onlyTag_spec hf (c, t) hmt (hu.mono (c, t) hmt x u hpu ht)
    subst hj
    simp only [seeTag, lookup_of_mem hnd hm]
    exact hcov u hpu

theorem covers_of_depth {α : Type u} (enc : α → Value) (view : Value → Value)
    (h : ∀ a, (∀ b, (enc b).depth < (enc a).depth → Covers (enc b) view) → Covers (enc a) view) (a : α) :
    Covers (enc a) view := by
  have key : ∀ n, ∀ a, (enc a).depth < n → Covers (enc a) view := by
    intro n
    induction n with
    | zero => intro a ha; exact absurd ha (Nat.not_lt_zero _)
    | succ n ih => intro a ha; exact h a fun b hb => ih b (by omega)
  exact key _ a (Nat.lt_succ_self _)

private theorem itemsPart_covers {β : Type u} {e : β → Value} {g : Value → Value} :
    ∀ {xs : List β} {ys : List Value}, (∀ y ∈ xs, Covers (e y) g) → ItemsPart (xs.map e) ys →
      ItemsPart (xs.map e) (ys.map g)
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, h, .cons hp t =>
    .cons (h _ List.mem_cons_self _ hp) (itemsPart_covers (fun y hy => h y (List.mem_cons_of_mem _ hy)) t)

theorem covers_arrEnc {β : Type u} {e : β → Value} {g : Value → Value} {xs : Array β}
    (h : ∀ y ∈ xs, Covers (e y) g) : Covers (arrEnc e xs) (arrView g) := by
  intro u hu
  have he : arrEnc e xs = .array ⟨xs.toList.map e⟩ := by
    simp only [arrEnc]
    exact congrArg Value.array (Array.ext' (by simp))
  rw [he] at hu ⊢
  cases hu with
  | array hp =>
    rename_i ys
    show Value.Part _ (.array (Array.map g ⟨ys⟩))
    rw [show Array.map g ⟨ys⟩ = ⟨ys.map g⟩ from Array.ext' (by simp)]
    exact .array (itemsPart_covers (fun y hy => h y (Array.mem_toList_iff.mp hy)) hp)

theorem covers_listEnc {β : Type u} {e : β → Value} {g : Value → Value} {xs : List β}
    (h : ∀ y ∈ xs, Covers (e y) g) : Covers (listEnc e xs) (arrView g) :=
  covers_arrEnc fun y hy => h y (by simpa using hy)

theorem covers_optEnc {β : Type u} {e : β → Value} {g : Value → Value} {o : Option β}
    (h : ∀ y, o = some y → Covers (e y) g) (hk : Keeps g) : Covers (optEnc e o) g := by
  cases o with
  | none =>
    intro u hu
    cases hu
    show Value.null.Part (g .null)
    rw [(hk .null).mpr rfl]
    exact .null
  | some y => exact h y rfl

theorem covers_prodEnc {β γ : Type u} {e₁ : β → Value} {e₂ : γ → Value} {g₁ g₂ : Value → Value} {p : β × γ}
    (h₁ : Covers (e₁ p.1) g₁) (h₂ : Covers (e₂ p.2) g₂) : Covers (prodEnc e₁ e₂ p) (prodView g₁ g₂) := by
  intro u hu
  match u, hu with
  | .array ⟨[a, b]⟩, .array (.cons ha (.cons hb .nil)) =>
    show Value.Part _ (.array #[g₁ a, g₂ b])
    exact .array (.cons (h₁ a ha) (.cons (h₂ b hb) .nil))

end ExactJSON.Derive

end

public section

namespace ExactJSON.Derive

/--
`derive_json T₁, …, Tₙ` derives `ExactJSON.ToValue`, `ExactJSON.FromValue` and `ExactJSON.LawfulValue` for each
structure or inductive type `Tᵢ`, and `derive_json C₁, …, Cₖ for T₁, …, Tₙ` derives only the classes `Cⱼ`.

A structure is written as a table of its fields. An inductive type writes a constructor as its name, or as a table of
one key, its name, holding its arguments, unless a style before the classes and types says otherwise:
* `derive_json (internal "kind") T` writes a constructor as a table of its named arguments and its name under `"kind"`;
* `derive_json (adjacent "method" "params") T` writes it as a table of its name under `"method"` and its arguments,
  if it has any, under `"params"`;
* `derive_json (untagged) T` writes it as its arguments alone.

A `derive_json` that fails adds none of its declarations.
-/
syntax (name := deriveJson) "derive_json " ("(" ident (ppSpace str)* ") ")? (atomic(ident,+ " for "))? ident,+ :
  command

end ExactJSON.Derive

end

public meta section

namespace ExactJSON.Derive
open Lean Elab Command Term Meta Parser.Term Lean.Elab.Deriving

inductive Shape where
  | noArgs
  | single
  | positional
  | named
  deriving Inhabited

inductive Nest where
  | self
  | closed
  | array (n : Nest)
  | list (n : Nest)
  | option (n : Nest)
  | prod (a b : Nest)
  deriving Inhabited

structure Fld where
  name : Name
  key : String
  optional : Bool
  nest : Option Nest
  const? : Option String := none
  deriving Inhabited

def Fld.recursive (f : Fld) : Bool := f.nest.isSome

def Fld.nestAt (f : Fld) (useOpt : Bool) : Option Nest :=
  if useOpt && f.optional then
    match f.nest with
    | some (.option n) => some n
    | n => n
  else f.nest

def Fld.nested (f : Fld) : Bool :=
  match f.nest with
  | some .self | none => false
  | _ => true

structure Ctor where
  name : Name
  tag : String
  shape : Shape
  fields : Array Fld
  numParams : Nat
  kind? : Option String := none
  test? : Option (Bool × String) := none
  deriving Inhabited

inductive SumStyle where
  | external
  | internal (tag : String)
  | adjacent (tag content : String)
  | untagged
  deriving Inhabited

def fieldKey (n : Name) : CoreM String := do
  let .str .anonymous s := n.eraseMacroScopes | throwError "invalid field name {n}"
  return (s.dropEndWhile (· == '?')).copy

def checkKeys (fields : Array Fld) : CoreM Unit := do
  for i in [0:fields.size] do
    for j in [i + 1:fields.size] do
      if fields[i]!.key == fields[j]!.key then
        throwError "`{fields[i]!.name}` and `{fields[j]!.name}` would both be written under the key {repr fields[i]!.key}"

def checkType (indVal : InductiveVal) : MetaM Unit := do
  if indVal.all.length > 1 then
    throwError "deriving ExactJSON instances for mutual inductive types is not supported"
  if indVal.numIndices > 0 then
    throwError "deriving ExactJSON instances for indexed families is not supported"

def nestOf (ind : Name) : Nat → Expr → MetaM (Option Nest)
  | 0, _ => throwError "nested too deeply"
  | n + 1, type => do
    let type := (← instantiateMVars type).consumeMData
    if (type.find? (·.isConstOf ind)).isNone then return none
    if type.isAppOf ind then return some .self
    let sub (t : Expr) : MetaM Nest := return (← nestOf ind n t).getD .closed
    match type.getAppFn.constName?, type.getAppArgs with
    | some ``Array, #[a] => return some (.array (← sub a))
    | some ``List, #[a] => return some (.list (← sub a))
    | some ``Option, #[a] =>
      match ← nestOf ind n a with
      | some (.option _) => throwError "an option of an option"
      | some m => return some (.option m)
      | none => return none
    | some ``Prod, #[a, b] => return some (.prod (← sub a) (← sub b))
    | _, _ => throwError "another type"

def checkField (indVal : InductiveVal) (name : Name) (type : Expr) (earlier : Array Expr) : MetaM (Bool × Option Nest) := do
  if ← isProp type then
    throwError "field `{name}` is a proof, which JSON does not hold"
  if earlier.any fun x => type.containsFVar x.fvarId! then
    throwError "the type of field `{name}` depends on another field"
  let type := type.consumeMData
  let nest ← try nestOf indVal.name 64 type catch _ =>
    throwError "field `{name}` holds `{privateToUserName indVal.name}` other than as itself or inside arrays, lists, options of it and pairs"
  return (type.isAppOfArity ``Option 1, nest)

def structFields (indVal : InductiveVal) : MetaM (Array Fld) := do
  let names := getStructureFieldsFlattened (← getEnv) indVal.name (includeSubobjectFields := false)
  forallBoundedTelescope indVal.type indVal.numParams fun params _ => do
    withLocalDeclD `x (mkAppN (.const indVal.name (indVal.levelParams.map Level.param)) params) fun x => do
      let mut out := #[]
      for name in names do
        let type ← inferType (← mkProjection x name)
        let (optional, nest) ← checkField indVal name type #[x]
        out := out.push { name, key := ← fieldKey name, optional, nest }
      checkKeys out
      return out

def kindOfType (t : Expr) : MetaM (Option String) := do
  try
    let k ← whnfD (← mkAppOptM `ExactJSON.Derive.Kinded.kind #[some t, none, none])
    return k.constName?.map fun n => n.getString!
  catch _ => return none

def ctorsOf (indVal : InductiveVal) (wantKind : Bool := false) : MetaM (Array Ctor) := do
  indVal.ctors.toArray.mapM fun ctorName => do
    let ctorInfo ← getConstInfoCtor ctorName
    forallTelescopeReducing ctorInfo.type fun xs _ => do
      let mut fields := #[]
      let mut named := true
      let mut earlier := #[]
      for i in [0:ctorInfo.numFields] do
        let x := xs[indVal.numParams + i]!
        let decl ← x.fvarId!.getDecl
        let (optional, nest) ← checkField indVal decl.userName decl.type earlier
        earlier := earlier.push x
        if decl.userName.hasMacroScopes || decl.userName.isAnonymous then named := false
        let key ← if named then fieldKey decl.userName else pure ""
        fields := fields.push { name := decl.userName, key, optional, nest }
      let shape :=
        if fields.isEmpty then Shape.noArgs
        else if named then Shape.named
        else if fields.size == 1 then Shape.single
        else Shape.positional
      if named then checkKeys fields
      let kind? ← if wantKind && ctorInfo.numFields == 1 then kindOfType (← inferType xs[indVal.numParams]!)
        else pure none
      return { name := ctorName, tag := ctorName.eraseMacroScopes.getString!, shape, fields,
               numParams := indVal.numParams, kind? }

def prepareCtors (indVal : InductiveVal) (style : SumStyle) (ctors : Array Ctor) : MetaM (Array Ctor) := do
  match style with
  | .external => return ctors
  | .adjacent t c =>
    if t == c then throwError "an adjacently tagged type needs two different keys, not {repr t} twice"
    return ctors
  | .internal t =>
    ctors.mapM fun c => do
      match c.shape with
      | .single | .positional =>
        throwError "constructor `{privateToUserName c.name}` of an internally tagged type needs named arguments, or none"
      | _ => pure ()
      if c.fields.any (·.key == t) then
        throwError "constructor `{privateToUserName c.name}` has an argument written under the key {repr t}, which holds the constructor's name"
      let tagFld : Fld := { name := `tag, key := t, optional := false, nest := none, const? := some c.tag }
      return { c with shape := Shape.named, fields := c.fields.push tagFld }
  | .untagged =>
    if indVal.isRec then
      throwError "deriving ExactJSON instances for recursive untagged types is not supported"
    let kindOf (c : Ctor) : MetaM String := match c.shape with
      | .named => pure "table"
      | .positional => pure "array"
      | .single => match c.kind? with
        | some k => pure k
        | none => throwError "the argument of constructor `{privateToUserName c.name}` has no single JSON kind (no `ExactJSON.Derive.Kinded` instance), so an untagged value cannot be told to be one"
      | .noArgs => throwError "constructor `{privateToUserName c.name}` of an untagged type needs arguments"
    let kinds ← ctors.mapM kindOf
    let mut out := #[]
    for h : i in [0:ctors.size] do
      let c := ctors[i]
      let k := kinds[i]!
      let same := (Array.range ctors.size).filter fun j => j != i && kinds[j]! == k
      if same.isEmpty then
        out := out.push { c with test? := some (true, k) }
      else if k == "table" && (c.shape matches .named) && same.all (fun j => ctors[j]!.shape matches .named) then
        let others := same.map (ctors[·]!)
        match c.fields.find? fun f => !f.optional && others.all fun o => !o.fields.any (·.key == f.key) with
        | some f => out := out.push { c with test? := some (false, f.key) }
        | none => throwError "every key that constructor `{privateToUserName c.name}` always writes is one another table constructor writes too, so an untagged value cannot be told to be one"
      else
        throwError "constructors `{privateToUserName c.name}` and `{privateToUserName ctors[same[0]!]!.name}` both write {k}s, so an untagged value cannot tell them apart"
    return out

def sortByKey {α : Type} (xs : Array α) (key : α → String) : Array α :=
  xs.qsort (key · < key ·)

def strLit (s : String) : Term := Syntax.mkStrLit s

def schemaTerm (fields : Array Fld) : TermElabM Term := do
  let elems ← (sortByKey fields (·.key)).mapM fun f => do
    let b ← if f.optional then `(true) else `(false)
    `(($(strLit f.key), $b))
  `([$elems,*])

def memTerm (i : Nat) : TermElabM Term := do
  let mut t ← `(List.Mem.head _)
  for _ in [0:i] do
    t ← `(List.Mem.tail _ $t)
  return t

def keysSortedProof (keys : Array String) : TermElabM Term := do
  if keys.isEmpty then return ← `(ExactJSON.Derive.keysIncrease_nil)
  let mut chain ← `(ExactJSON.Derive.keysIncreaseFrom_nil)
  for _ in [1:keys.size] do
    chain ← `(ExactJSON.Derive.keysIncreaseFrom_cons (ExactJSON.Derive.string_lt rfl) $chain)
  `(ExactJSON.Derive.keysIncrease_cons $chain)

def keysSorted (keys : Array String) : TermElabM Term := do
  let lits := keys.map strLit
  `((show ExactJSON.keysIncrease [$lits,*] = true from $(← keysSortedProof keys)))

def sortedKeys (fields : Array Fld) : Array String := (sortByKey fields (·.key)).map (·.key)

structure Params where
  implicit : Array (TSyntax ``bracketedBinder)
  types : Array Ident
  indType : Term

def params (indVal : InductiveVal) : TermElabM Params := do
  let argNames ← mkInductArgNames indVal
  let implicit ← argNames.mapM fun n => `(bracketedBinderF| {$(mkIdent n)})
  let types ← forallBoundedTelescope indVal.type indVal.numParams fun xs _ => do
    let mut out := #[]
    for h : i in [0:xs.size] do
      try
        let c ← mkAppM ``ToValue #[xs[i]]
        if ← isTypeCorrect c then out := out.push (mkIdent argNames[i]!)
      catch _ => pure ()
    return out
  return { implicit, types, indType := ← mkInductiveApp indVal argNames }

def instBinders (ps : Params) (classes : List Name) : TermElabM (Array (TSyntax ``bracketedBinder)) := do
  let mut out := ps.implicit
  for t in ps.types do
    for c in classes do
      out := out.push (← `(bracketedBinderF| [$(mkCIdent c) $t]))
  return out

def fresh (n : Name) : TermElabM Ident := return mkIdent (← mkFreshUserName n)

def auxName (declName : Name) (suffix : String) : Ident :=
  mkIdent (`exactJSON ++ privateToUserName declName.eraseMacroScopes ++ .mkSimple suffix)

def unfoldName (declName : Name) (ctor : Ctor) : Ident := auxName declName ("toValue_" ++ ctor.tag)

def realArgs {α : Type} (ctor : Ctor) (args : Array α) : Array α :=
  (ctor.fields.zip args).filterMap fun (f, a) => if f.const?.isSome then none else some a

def ctorPattern (indVal : InductiveVal) (ctor : Ctor) (vars : Array Ident) : TermElabM Term := do
  let holes ← (Array.range indVal.numParams).mapM fun _ => `(_)
  let real := realArgs ctor vars
  `(@$(mkIdent ctor.name):ident $holes:term* $real:term*)

def encW (auxTo : Ident) : Nest → Term → TermElabM Term
  | .self, x => `($auxTo $x)
  | .closed, x => `(ExactJSON.toValue $x)
  | .array n, x => do
    let y ← fresh `y
    `(ExactJSON.Derive.arrEncW $x fun $y _ => $(← encW auxTo n y))
  | .list n, x => do
    let y ← fresh `y
    `(ExactJSON.Derive.listEncW $x fun $y _ => $(← encW auxTo n y))
  | .option n, x => do
    let y ← fresh `y
    `(ExactJSON.Derive.optEncW $x fun $y _ => $(← encW auxTo n y))
  | .prod a b, x => do
    let y ← fresh `y
    let z ← fresh `z
    `(ExactJSON.Derive.prodEncW $x (fun $y _ => $(← encW auxTo a y)) (fun $z _ => $(← encW auxTo b z)))

def encF (auxTo : Ident) : Nest → TermElabM Term
  | .self => `($auxTo)
  | .closed => `(ExactJSON.toValue)
  | .array n => do `(ExactJSON.Derive.arrEnc $(← encF auxTo n))
  | .list n => do `(ExactJSON.Derive.listEnc $(← encF auxTo n))
  | .option n => do `(ExactJSON.Derive.optEnc $(← encF auxTo n))
  | .prod a b => do `(ExactJSON.Derive.prodEnc $(← encF auxTo a) $(← encF auxTo b))

def itemTerm (auxTo : Ident) (wf : Bool) (f : Fld) (x : Term) : TermElabM Term :=
  match f.nest with
  | none => `(ExactJSON.toValue $x)
  | some n => if wf then encW auxTo n x else do `($(← encF auxTo n) $x)

def entryTerm (auxTo : Ident) (wf : Bool) (f : Fld) (access : Term) : TermElabM Term :=
  if let some k := f.const? then `(some (ExactJSON.Value.string $(strLit k))) else
  match f.nestAt true, f.optional with
  | none, true => `(Option.map ExactJSON.toValue $access)
  | none, false => `(some (ExactJSON.toValue $access))
  | some n, true => do
    if wf then
      let y ← fresh `y
      `(ExactJSON.Derive.optEntryW $access fun $y _ => $(← encW auxTo n y))
    else `(Option.map $(← encF auxTo n) $access)
  | some n, false => do
    if wf then `(some $(← encW auxTo n access)) else `(some ($(← encF auxTo n) $access))

def encodeRecord (auxTo : Ident) (wf : Bool) (fields : Array Fld) (access : Array Term) : TermElabM Term := do
  let order := sortByKey (Array.range fields.size) (fields[·]!.key)
  let entries ← order.mapM fun i => entryTerm auxTo wf fields[i]! access[i]!
  `(ExactJSON.Derive.record $(← schemaTerm fields) [$entries,*])

def ctorPayload (auxTo : Ident) (wf : Bool) (ctor : Ctor) (vars : Array Ident) : TermElabM Term := do
  match ctor.shape with
    | .noArgs => `(none)
    | .single => `(some $(← itemTerm auxTo wf ctor.fields[0]! ⟨vars[0]!.raw⟩))
    | .positional => do
      let items ← (Array.range vars.size).mapM fun i => itemTerm auxTo wf ctor.fields[i]! ⟨vars[i]!.raw⟩
      `(some (ExactJSON.Value.array ⟨[$items,*]⟩))
    | .named => do `(some $(← encodeRecord auxTo wf ctor.fields (vars.map (⟨·.raw⟩))))

def tagFirst (t c : String) : Bool := decide (t < c)

def boolLit (b : Bool) : TermElabM Term := if b then `(true) else `(false)

def wrapTerm : SumStyle → TermElabM Term
  | .external => `(ExactJSON.Derive.ofTag)
  | .adjacent t c => do `(ExactJSON.Derive.adjWrap $(strLit t) $(strLit c) $(← boolLit (tagFirst t c)))
  | .internal _ | .untagged => `(ExactJSON.Derive.intWrap)

def encodeCtor (wrap : Term) (auxTo : Ident) (wf : Bool) (ctor : Ctor) (vars : Array Ident) : TermElabM Term := do
  `($wrap ($(strLit ctor.tag), $(← ctorPayload auxTo wf ctor vars)))

def varBinders (vars : Array Ident) : TermElabM (Array (TSyntax ``bracketedBinder)) :=
  vars.mapM fun v => `(bracketedBinderF| ($v : _))

def kindProof (ctor : Ctor) (vars : Array Ident) : TermElabM Term :=
  match ctor.shape with
  | .named => `(ExactJSON.Derive.kind_record)
  | .positional => `(ExactJSON.Derive.kind_array)
  | _ => `(ExactJSON.Derive.Kinded.toValue_kind $(vars[0]!))

def payloadValue (auxTo : Ident) (ctor : Ctor) (vars : Array Ident) : TermElabM Term := do
  match ctor.shape with
    | .noArgs => `(ExactJSON.Value.null)
    | .single => itemTerm auxTo false ctor.fields[0]! ⟨vars[0]!.raw⟩
    | .positional => do
      let items ← (Array.range vars.size).mapM fun i => itemTerm auxTo false ctor.fields[i]! ⟨vars[i]!.raw⟩
      `(ExactJSON.Value.array ⟨[$items,*]⟩)
    | .named => do encodeRecord auxTo false ctor.fields (vars.map (⟨·.raw⟩))

def neNullProof (style : SumStyle) (auxTo : Ident) (ctor : Ctor) (vars : Array Ident) : TermElabM Term := do
  let payload ← ctorPayload auxTo false ctor vars
  let value ← payloadValue auxTo ctor vars
  match style with
  | .external => `(ExactJSON.Derive.ofTag_ne_null ($(strLit ctor.tag), $payload))
  | .adjacent t c => `(ExactJSON.Derive.adjWrap_ne_null $(strLit t) $(strLit c) $(← boolLit (tagFirst t c)) ($(strLit ctor.tag), $payload))
  | .internal _ => `((ExactJSON.Derive.record_ne_null : $value ≠ ExactJSON.Value.null))
  | .untagged => `(ExactJSON.Derive.ne_null_of_kind (v := $value) $(← kindProof ctor vars) (by decide))

def styledCtors (indVal : InductiveVal) (style : SumStyle) : TermElabM (Array Ctor) := do
  prepareCtors indVal style (← ctorsOf indVal (style matches .untagged))

def isWF (env : Environment) (indVal : InductiveVal) (fields : Array Fld) : Bool :=
  fields.any (·.nested) || (isStructure env indVal.name && fields.any (·.recursive))

def mkToValueCmds (style : SumStyle) (declName : Name) : TermElabM (Array Command) := do
  let indVal ← getConstInfoInduct declName
  checkType indVal
  let ctx ← mkContext ``ToValue "toValue" declName
  let auxTo := auxName declName "toValue"
  let ps ← params indVal
  let binders ← instBinders ps [``ToValue]
  let x ← fresh `x
  let notNullName ← mkInstName ``NotNull declName
  let env ← getEnv
  if isStructure env declName then
    let fields ← structFields indVal
    if !isWF env indVal fields then
      let access ← fields.mapM fun f => `($x.$(mkIdent f.name):ident)
      return #[
        ← `(def $auxTo:ident $binders:bracketedBinder* ($x : $(ps.indType)) : ExactJSON.Value :=
          $(← encodeRecord auxTo false fields access)),
        ← `(instance $(mkIdent ctx.instName):ident $binders:bracketedBinder* : ExactJSON.ToValue $(ps.indType) := ⟨$auxTo⟩),
        ← `(instance $(mkIdent notNullName):ident $binders:bracketedBinder* : ExactJSON.NotNull $(ps.indType) :=
          ⟨fun _ => ExactJSON.Derive.record_ne_null⟩)]
    let ctor := (← ctorsOf indVal)[0]!
    let vars ← fields.mapM fun _ => fresh `a
    let pat ← ctorPattern indVal ctor vars
    let access : Array Term := vars.map (⟨·.raw⟩)
    let unfold := unfoldName declName ctor
    let a ← fresh `a
    return #[
      ← `(def $auxTo:ident $binders:bracketedBinder* ($x : $(ps.indType)) : ExactJSON.Value :=
          match $x:ident with
          | $pat:term => $(← encodeRecord auxTo true fields access)
        termination_by sizeOf $x
        decreasing_by all_goals (simp_wf; omega)),
      ← `(theorem $unfold:ident $binders:bracketedBinder* $(← varBinders vars):bracketedBinder* :
          $auxTo $pat = $(← encodeRecord auxTo false fields access) := by
        rw [$auxTo:ident] <;> first | rfl | simp only [ExactJSON.Derive.arrEncW_eq, ExactJSON.Derive.listEncW_eq,
          ExactJSON.Derive.optEncW_eq, ExactJSON.Derive.optEntryW_eq, ExactJSON.Derive.prodEncW_eq]),
      ← `(instance $(mkIdent ctx.instName):ident $binders:bracketedBinder* : ExactJSON.ToValue $(ps.indType) := ⟨$auxTo⟩),
      ← `(instance $(mkIdent notNullName):ident $binders:bracketedBinder* : ExactJSON.NotNull $(ps.indType) :=
          ⟨fun $a => match $a:ident with
            | $pat:term => by
              show $auxTo $pat ≠ ExactJSON.Value.null
              rw [$unfold:ident]
              exact ExactJSON.Derive.record_ne_null⟩)]
  let ctors ← styledCtors indVal style
  let wrap ← wrapTerm style
  let wf := isWF env indVal (ctors.flatMap (·.fields))
  let mut alts := #[]
  let mut nnAlts := #[]
  let mut unfolds := #[]
  for ctor in ctors do
    let vars ← ctor.fields.mapM fun _ => fresh `a
    let pat ← ctorPattern indVal ctor vars
    alts := alts.push (← `(matchAltExpr| | $pat:term => $(← encodeCtor wrap auxTo wf ctor vars)))
    if wf then
      let unfold := unfoldName declName ctor
      unfolds := unfolds.push (← `(theorem $unfold:ident $binders:bracketedBinder* $(← varBinders (realArgs ctor vars)):bracketedBinder* :
          $auxTo $pat = $(← encodeCtor wrap auxTo false ctor vars) := by
        rw [$auxTo:ident] <;> first | rfl | simp only [ExactJSON.Derive.arrEncW_eq, ExactJSON.Derive.listEncW_eq,
          ExactJSON.Derive.optEncW_eq, ExactJSON.Derive.optEntryW_eq, ExactJSON.Derive.prodEncW_eq]))
      nnAlts := nnAlts.push (← `(matchAltExpr| | $pat:term => by
        show $auxTo $pat ≠ ExactJSON.Value.null
        rw [$unfold:ident]
        exact $(← neNullProof style auxTo ctor vars)))
    else
      nnAlts := nnAlts.push (← `(matchAltExpr| | $pat:term => by
        show $auxTo $pat ≠ ExactJSON.Value.null
        exact $(← neNullProof style auxTo ctor vars)))
  let a ← fresh `a
  let body ← `(match $x:ident with $alts:matchAlt*)
  let defCmd ← if wf then
      `(def $auxTo:ident $binders:bracketedBinder* ($x : $(ps.indType)) : ExactJSON.Value := $body
        termination_by sizeOf $x
        decreasing_by all_goals (simp_wf; omega))
    else `(def $auxTo:ident $binders:bracketedBinder* ($x : $(ps.indType)) : ExactJSON.Value := $body)
  return #[defCmd] ++ unfolds ++ #[
    ← `(instance $(mkIdent ctx.instName):ident $binders:bracketedBinder* : ExactJSON.ToValue $(ps.indType) := ⟨$auxTo⟩),
    ← `(instance $(mkIdent notNullName):ident $binders:bracketedBinder* : ExactJSON.NotNull $(ps.indType) :=
      ⟨fun $a => match $a:ident with $nnAlts:matchAlt*⟩)]

def readN (decode : Term) : Nest → TermElabM Term
  | .self => pure decode
  | .closed => `(ExactJSON.fromValue?)
  | .array n => do `(ExactJSON.Derive.arrRead $(← readN decode n))
  | .list n => do `(ExactJSON.Derive.listRead $(← readN decode n))
  | .option n => do `(ExactJSON.Derive.optRead $(← readN decode n))
  | .prod a b => do `(ExactJSON.Derive.prodRead $(← readN decode a) $(← readN decode b))

def readerOf (decode : Term) (f : Fld) (useOpt : Bool) : TermElabM Term :=
  match f.nestAt useOpt with
  | some n => readN decode n
  | none => `(ExactJSON.fromValue?)

def readerTerm (fields : Array Fld) (lam : Term) (read : Fld → Bool → TermElabM Term) (useOpt : Bool)
    (keyOf : Nat → String) (order : Array Nat) : TermElabM Term := do
  let mut r ← `(ExactJSON.Derive.Rd.pure $lam)
  for i in order do
    let f := fields[i]!
    let rd ← if let some k := f.const? then
        `(ExactJSON.Derive.req (ExactJSON.Derive.constRead $(strLit k)) $(strLit (keyOf i)))
      else if useOpt && f.optional then `(ExactJSON.Derive.opt $(← read f useOpt) $(strLit (keyOf i)))
      else `(ExactJSON.Derive.req $(← read f useOpt) $(strLit (keyOf i)))
    r ← `(ExactJSON.Derive.Rd.ap $r $rd)
  return r

def keyOrder (fields : Array Fld) : Array Nat := sortByKey (Array.range fields.size) (fields[·]!.key)

def structLambda (fields : Array Fld) (indType : Term) : TermElabM Term := do
  if fields.isEmpty then return ← `((⟨⟩ : $indType))
  let order := keyOrder fields
  let ys ← fields.mapM fun _ => fresh `y
  let names := fields.map (mkIdent ·.name)
  let sortedYs := order.map (ys[·]!)
  `(fun $sortedYs:ident* => ({ $[$names:ident := $ys],* } : $indType))

def ctorApp (ctor : Ctor) (args : Array Term) : TermElabM Term := do
  let holes ← (Array.range ctor.numParams).mapM fun _ => `(_)
  let real := realArgs ctor args
  `(@$(mkIdent ctor.name):ident $holes:term* $real:term*)

def ctorLambda (ctor : Ctor) (order : Array Nat) : TermElabM Term := do
  let ys ← ctor.fields.mapM fun _ => fresh `y
  let binders ← order.mapM fun i => do
    if ctor.fields[i]!.const?.isSome then `(funBinder| ($(ys[i]!) : Unit)) else `(funBinder| $(ys[i]!):ident)
  `(fun $binders* => $(← ctorApp ctor (ys.map (⟨·.raw⟩))))

def decodeAltBody (ctor : Ctor) (read : Fld → Bool → TermElabM Term) : TermElabM Term := do
  let tag := strLit ctor.tag
  match ctor.shape with
    | .noArgs => do `(ExactJSON.Derive.noArgs $tag $(← ctorApp ctor #[]))
    | .single => do
      let p ← fresh `p
      `(ExactJSON.Derive.withPayload $tag (fun $p => $(← ctorLambda ctor #[0]) <$> $(← read ctor.fields[0]! false) $p))
    | .positional => do
      let order := Array.range ctor.fields.size
      let r ← readerTerm ctor.fields (← ctorLambda ctor order) read false (fun i => s!"[{i}]") order
      `(ExactJSON.Derive.withPayload $tag (ExactJSON.Derive.decodeItems $tag $(quote ctor.fields.size) $r))
    | .named => do
      let order := keyOrder ctor.fields
      let r ← readerTerm ctor.fields (← ctorLambda ctor order) read true (ctor.fields[·]!.key) order
      `(ExactJSON.Derive.withPayload $tag (ExactJSON.Derive.decodeFields $tag $(← schemaTerm ctor.fields) $r))

def decodeAlt (ctor : Ctor) (read : Fld → Bool → TermElabM Term) : TermElabM Term := do
  `(($(strLit ctor.tag), $(← decodeAltBody ctor read)))

def typeLabel (declName : Name) : Term := strLit (privateToUserName declName.eraseMacroScopes).toString

def viewN (self : Term) : Nest → TermElabM Term
  | .self => `(ExactJSON.Derive.NView.self $self)
  | .closed => `(ExactJSON.Derive.NView.closed)
  | .array n => do `(ExactJSON.Derive.NView.arr $(← viewN self n))
  | .list n => do `(ExactJSON.Derive.NView.list $(← viewN self n))
  | .option n => do `(ExactJSON.Derive.NView.opt $(← viewN self n))
  | .prod a b => do `(ExactJSON.Derive.NView.prod $(← viewN self a) $(← viewN self b))

def viewChain (fields : Array Fld) (lam : Term) (result : Term) (useOpt : Bool) (keyOf : Nat → String)
    (order : Array Nat) (self : Term) : TermElabM Term := do
  let mut r ← `(ExactJSON.Derive.Rv.pure $lam)
  for i in order do
    let f := fields[i]!
    let k := strLit (keyOf i)
    let opt := useOpt && f.optional
    let cur := r
    let next : TermElabM Term := if f.const?.isSome then `(ExactJSON.Derive.Rv.apRec $cur $k id) else
      match f.nestAt useOpt, opt with
      | some .self, true => `(ExactJSON.Derive.Rv.apNestOpt $cur $k (ExactJSON.Derive.NView.self $self))
      | some .self, false => `(ExactJSON.Derive.Rv.apRec $cur $k $self)
      | some n, true => do `(ExactJSON.Derive.Rv.apNestOpt $cur $k $(← viewN self n))
      | some n, false => do `(ExactJSON.Derive.Rv.apNest $cur $k $(← viewN self n))
      | none, true => `(ExactJSON.Derive.Rv.apOpt $cur $k)
      | none, false => `(ExactJSON.Derive.Rv.ap $cur $k)
    r ← next
  `(($r : ExactJSON.Derive.Rv $result).views)

def payloadView (ctor : Ctor) (result self : Term) : TermElabM Term := do
  match ctor.shape with
  | .noArgs => `(id)
  | .single => do
    `(ExactJSON.Derive.firstView $(← viewChain ctor.fields (← ctorLambda ctor #[0]) result false (fun _ => "[0]") #[0] self))
  | .positional => do
    let order := Array.range ctor.fields.size
    `(ExactJSON.Derive.itemsView
      $(← viewChain ctor.fields (← ctorLambda ctor order) result false (fun i => s!"[{i}]") order self))
  | .named => do
    let order := keyOrder ctor.fields
    `(ExactJSON.Value.keepWith $(← viewChain ctor.fields (← ctorLambda ctor order) result true (ctor.fields[·]!.key) order self))

def altViews (sorted : Array Ctor) (result self : Term) : TermElabM Term := do
  let entries ← sorted.mapM fun c => do `(($(strLit c.tag), $(← payloadView c result self)))
  `([$entries,*])

def testsTerm (ctors : Array Ctor) : TermElabM Term := do
  let elems ← ctors.mapM fun c => do
    match c.test? with
    | some (true, k) => `(($(strLit c.tag), ExactJSON.Value.kindIs $(mkIdent (`ExactJSON.Value.Kind ++ .mkSimple k))))
    | some (false, r) => `(($(strLit c.tag), ExactJSON.Value.hasKey $(strLit r)))
    | none => throwError "constructor `{c.name}` has no test"
  `([$elems,*])

def caseLists (ctors : Array Ctor) (result self : Term) : TermElabM Term := do
  let entries ← ctors.mapM fun c => do
    let order := keyOrder c.fields
    `(($(strLit c.tag), $(← viewChain c.fields (← ctorLambda c order) result true (c.fields[·]!.key) order self)))
  `([$entries,*])

def sumView (style : SumStyle) (ctors : Array Ctor) (result self : Term) : TermElabM Term :=
  match style with
  | .external => do `(ExactJSON.Value.keepWith $(← altViews ctors result self))
  | .adjacent t c => do `(ExactJSON.Value.keepAdjacent $(strLit t) $(strLit c) $(← altViews ctors result self))
  | .internal t => do `(ExactJSON.Value.keepTagged $(strLit t) $(← caseLists ctors result self))
  | .untagged => do
    `(ExactJSON.Value.keepUnique (ExactJSON.Derive.ucases $(← testsTerm ctors) $(← altViews ctors result self)))

def decodeSum (style : SumStyle) (ctors : Array Ctor) (alts v : Term) : TermElabM Term :=
  match style with
  | .external => `(ExactJSON.Derive.decodeTagged $alts $v)
  | .adjacent t c => do `(ExactJSON.Derive.decodeAdjacent $(strLit t) $(strLit c) $(← boolLit (tagFirst t c)) $alts $v)
  | .internal t => `(ExactJSON.Derive.decodeInternal $(strLit t) $alts $v)
  | .untagged => do `(ExactJSON.Derive.decodeUntagged $(← testsTerm ctors) $alts $v)

def viewStepTerm (style : SumStyle) (ctors : Array Ctor) (result : Term) : TermElabM Term := do
  let self ← fresh `self
  let v ← fresh `v
  `(fun $self $v => $(← sumView style ctors result self) $v)

def agreeN (h : Term) : Nest → TermElabM Term
  | .self => pure h
  | .closed => `(fun _ _ => rfl)
  | .array n => do `(ExactJSON.Derive.agree_arr $(← agreeN h n))
  | .list n => do `(ExactJSON.Derive.agree_arr $(← agreeN h n))
  | .option n => agreeN h n
  | .prod a b => do `(ExactJSON.Derive.agree_prod $(← agreeN h a) $(← agreeN h b))

def agreeChain (h : Term) (fields : Array Fld) (order : Array Nat) (useOpt : Bool) : TermElabM Term := do
  let mut t ← `(ExactJSON.Derive.Agree.nil)
  for i in order.reverse do
    let fa ← match fields[i]!.nestAt useOpt with
      | some n => agreeN h n
      | none => `(fun _ _ => rfl)
    t ← `(ExactJSON.Derive.Agree.cons $fa $t)
  return t

def respectsTerm (style : SumStyle) (ctors : Array Ctor) : TermElabM Term := do
  let self ← fresh `self
  let self' ← fresh `self'
  let v ← fresh `v
  let h ← fresh `h
  let u ← fresh `u
  let hu ← fresh `hu
  if style matches .internal _ then
    let mut t ← `(ExactJSON.Derive.CasesAgree.nil)
    for c in ctors.reverse do
      t ← `(ExactJSON.Derive.CasesAgree.cons $(← agreeChain h c.fields (keyOrder c.fields) true) $t)
    return ← `(fun $self $self' $v $h => ExactJSON.Derive.keepTagged_agree (w := $v) $t)
  let mut t ← `(ExactJSON.Derive.Agree.nil)
  for c in ctors.reverse do
    let pa ← match c.shape with
      | .noArgs => `(fun _ _ => rfl)
      | .single => `(fun $u $hu => ExactJSON.Derive.firstView_agree $(← agreeChain h c.fields #[0] false) $u $hu)
      | .positional => `(fun $u $hu => ExactJSON.Derive.itemsView_agree
          (ExactJSON.Derive.Agree.mono (Nat.le_of_lt $hu) $(← agreeChain h c.fields (Array.range c.fields.size) false)))
      | .named => `(fun $u $hu => ExactJSON.Derive.keepWith_agree
          (ExactJSON.Derive.Agree.mono (Nat.le_of_lt $hu) $(← agreeChain h c.fields (keyOrder c.fields) true)))
    t ← `(ExactJSON.Derive.Agree.cons $pa $t)
  match style with
  | .adjacent _ _ => `(fun $self $self' $v $h => ExactJSON.Derive.keepAdjacent_agree (w := $v) $t)
  | _ => `(fun $self $self' $v $h => ExactJSON.Derive.keepWith_agree (v := $v) $t)

def recordRespects (fields : Array Fld) : TermElabM Term := do
  let self ← fresh `self
  let self' ← fresh `self'
  let v ← fresh `v
  let h ← fresh `h
  `(fun $self $self' $v $h => ExactJSON.Derive.keepWith_agree (v := $v) $(← agreeChain h fields (keyOrder fields) true))

def mkFromValueCmds (style : SumStyle) (declName : Name) : TermElabM (Array Command) := do
  let indVal ← getConstInfoInduct declName
  checkType indVal
  let ctx ← mkContext ``FromValue "fromValue" declName
  let auxFrom := auxName declName "fromValue"
  let auxStep := auxName declName "step"
  let ps ← params indVal
  let binders ← instBinders ps [``FromValue]
  let v ← fresh `v
  let resultType ← `(Except String $(ps.indType))
  let inst (view : Term) : TermElabM Command :=
    `(instance $(mkIdent ctx.instName):ident $binders:bracketedBinder* : ExactJSON.FromValue $(ps.indType) :=
      ⟨$auxFrom, $view⟩)
  let idView ← `(id)
  let plain : Fld → Bool → TermElabM Term := fun _ _ => `(ExactJSON.fromValue?)
  let decode ← fresh `decode
  let readRec : Fld → Bool → TermElabM Term := readerOf decode
  let viewSelf ← `(ExactJSON.FromValue.view (α := $(ps.indType)))
  if isStructure (← getEnv) declName then
    let fields ← structFields indVal
    let lam ← structLambda fields ps.indType
    if !fields.any (·.recursive) then
      let r ← readerTerm fields lam plain true (fields[·]!.key) (keyOrder fields)
      let views ← viewChain fields lam ps.indType true (fields[·]!.key) (keyOrder fields) idView
      return #[← `(def $auxFrom:ident $binders:bracketedBinder* ($v : ExactJSON.Value) : $resultType :=
          ExactJSON.Derive.decodeFields $(typeLabel declName) $(← schemaTerm fields) $r $v),
        ← inst (← `(fun $v => ExactJSON.Value.keepWith $views $v))]
    let r ← readerTerm fields lam readRec true (fields[·]!.key) (keyOrder fields)
    let self ← fresh `self
    let vstep ← `(fun $self $v => ExactJSON.Value.keepWith
      $(← viewChain fields lam ps.indType true (fields[·]!.key) (keyOrder fields) self) $v)
    return #[
      ← `(def $auxStep:ident $binders:bracketedBinder* ($decode : ExactJSON.Value → $resultType) ($v : ExactJSON.Value) :
        $resultType := ExactJSON.Derive.decodeFields $(typeLabel declName) $(← schemaTerm fields) $r $v),
      ← `(def $auxFrom:ident $binders:bracketedBinder* ($v : ExactJSON.Value) : $resultType :=
        ExactJSON.Derive.fix $auxStep $v),
      ← inst (← `(fun $v => ExactJSON.Derive.fixView $vstep $v)),
      ← `(theorem $(auxName declName "view_eq"):ident $binders:bracketedBinder* ($v : ExactJSON.Value) :
        ExactJSON.FromValue.view (α := $(ps.indType)) $v =
          ExactJSON.Value.keepWith $(← viewChain fields lam ps.indType true (fields[·]!.key) (keyOrder fields) viewSelf) $v :=
        ExactJSON.Derive.fixView_eq (step := $vstep) $(← recordRespects fields) $v)]
  let ctors0 ← styledCtors indVal style
  let ctors := sortByKey ctors0 (·.tag)
  if !indVal.isRec then
    let alts ← ctors.mapM fun c => decodeAlt c plain
    return #[← `(def $auxFrom:ident $binders:bracketedBinder* ($v : ExactJSON.Value) : $resultType :=
        $(← decodeSum style ctors (← `([$alts,*])) v)),
      ← inst (← `(fun $v => $(← sumView style ctors ps.indType idView) $v))]
  let alts ← ctors.mapM fun c => decodeAlt c readRec
  return #[
    ← `(def $auxStep:ident $binders:bracketedBinder* ($decode : ExactJSON.Value → $resultType) ($v : ExactJSON.Value) :
      $resultType := $(← decodeSum style ctors (← `([$alts,*])) v)),
    ← `(def $auxFrom:ident $binders:bracketedBinder* ($v : ExactJSON.Value) : $resultType :=
      ExactJSON.Derive.fix $auxStep $v),
    ← inst (← `(fun $v => ExactJSON.Derive.fixView $(← viewStepTerm style ctors ps.indType) $v)),
    ← `(theorem $(auxName declName "view_eq"):ident $binders:bracketedBinder* ($v : ExactJSON.Value) :
      ExactJSON.FromValue.view (α := $(ps.indType)) $v =
        $(← sumView style ctors ps.indType viewSelf) $v :=
      ExactJSON.Derive.fixView_eq (step := $(← viewStepTerm style ctors ps.indType)) $(← respectsTerm style ctors) $v)]

def fitsTerm (fields : Array Fld) (order : Array Nat) : TermElabM Term := do
  let mut t ← `(ExactJSON.Derive.Fits.nil)
  for i in order.reverse do
    t ← if fields[i]!.optional then `(ExactJSON.Derive.Fits.opt $t) else `(ExactJSON.Derive.Fits.req $t)
  return t

def readsTerm (lam : Term) (order : Array Nat) (fact : Nat → TermElabM Term) (value : Nat → Term) : TermElabM Term := do
  let mut t ← `(ExactJSON.Derive.Reads.pure (b := $lam))
  let mut done : Array Term := #[]
  for i in order do
    let g ← if done.isEmpty then pure lam else `($lam $done*)
    t ← `(ExactJSON.Derive.Reads.ap (g := $g) (a := $(value i)) $t $(← fact i))
    done := done.push (value i)
  return t

def allValidTerm (order : Array Nat) (entry : Nat → Term → TermElabM Term) : TermElabM Term := do
  let mut t ← `(ExactJSON.Derive.AllValid.nil)
  for i in order.reverse do
    t ← entry i t
  return t

def keepsN (ihk : Term) : Nest → TermElabM Term
  | .self => pure ihk
  | .closed => `(fun w => (ExactJSON.LawfulValue.view_part w).null_iff)
  | .array _ | .list _ => `(ExactJSON.Derive.keeps_arrView _)
  | .option n => keepsN ihk n
  | .prod _ _ => `(ExactJSON.Derive.keeps_prodView _ _)

def nnN : Nest → TermElabM Term
  | .self | .closed => `(ExactJSON.NotNull.toValue_ne_null)
  | .array _ => `(ExactJSON.Derive.arrEnc_ne_null _)
  | .list _ => `(ExactJSON.Derive.listEnc_ne_null _)
  | .prod _ _ => `(ExactJSON.Derive.prodEnc_ne_null _ _)
  | .option _ => throwError "an option of an option"

def lawN (ihv ihk : Term) : Nest → TermElabM Term
  | .self => pure ihv
  | .closed => `(ExactJSON.LawfulValue.fromValue_iff)
  | .array n => do `(ExactJSON.Derive.lawful_arr $(← lawN ihv ihk n))
  | .list n => do `(ExactJSON.Derive.lawful_list $(← lawN ihv ihk n))
  | .option n => do `(ExactJSON.Derive.lawful_opt $(← lawN ihv ihk n) $(← keepsN ihk n) $(← nnN n))
  | .prod a b => do `(ExactJSON.Derive.lawful_prod $(← lawN ihv ihk a) $(← lawN ihv ihk b))

def partsN (h : Term) : Nest → TermElabM Term
  | .self => pure h
  | .closed => `(fun u _ => ExactJSON.LawfulValue.view_part u)
  | .array n | .list n => do `(ExactJSON.Derive.parts_arr $(← partsN h n))
  | .option n => partsN h n
  | .prod a b => do `(ExactJSON.Derive.parts_prod $(← partsN h a) $(← partsN h b))

def rtN (ih : Term) : Nest → Term → Term → TermElabM Term
  | .self, x, d => `($ih $x $d)
  | .closed, x, _ => `(ExactJSON.LawfulValue.fromValue_toValue $x)
  | .array n, _, d => do
    let y ← fresh `y
    let hy ← fresh `hy
    `(ExactJSON.Derive.arrRead_arrEnc fun $y $hy =>
      $(← rtN ih n y (← `(Nat.lt_of_le_of_lt (ExactJSON.Derive.depth_arrEnc $hy) $d))))
  | .list n, _, d => do
    let y ← fresh `y
    let hy ← fresh `hy
    `(ExactJSON.Derive.listRead_listEnc fun $y $hy =>
      $(← rtN ih n y (← `(Nat.lt_of_le_of_lt (ExactJSON.Derive.depth_listEnc $hy) $d))))
  | .option n, _, d => do
    let y ← fresh `y
    let hy ← fresh `hy
    `(ExactJSON.Derive.optRead_optEnc (fun $y $hy =>
      $(← rtN ih n y (← `(Nat.lt_of_le_of_lt (ExactJSON.Derive.depth_optEnc $hy) $d)))) $(← nnN n))
  | .prod a b, x, d => do
    `(ExactJSON.Derive.prodRead_prodEnc
      $(← rtN ih a (← `(Prod.fst $x)) (← `(Nat.lt_of_le_of_lt ExactJSON.Derive.depth_prodEnc₁ $d)))
      $(← rtN ih b (← `(Prod.snd $x)) (← `(Nat.lt_of_le_of_lt ExactJSON.Derive.depth_prodEnc₂ $d))))

def validN (ih : Term) : Nest → Term → Term → TermElabM Term
  | .self, x, d => `($ih $x $d)
  | .closed, x, _ => `(ExactJSON.LawfulValue.toValue_valid $x)
  | .array n, _, d => do
    let y ← fresh `y
    let hy ← fresh `hy
    `(ExactJSON.Derive.valid_arrEnc fun $y $hy =>
      $(← validN ih n y (← `(Nat.lt_of_le_of_lt (ExactJSON.Derive.depth_arrEnc $hy) $d))))
  | .list n, _, d => do
    let y ← fresh `y
    let hy ← fresh `hy
    `(ExactJSON.Derive.valid_listEnc fun $y $hy =>
      $(← validN ih n y (← `(Nat.lt_of_le_of_lt (ExactJSON.Derive.depth_listEnc $hy) $d))))
  | .option n, _, d => do
    let y ← fresh `y
    let hy ← fresh `hy
    `(ExactJSON.Derive.valid_optEnc fun $y $hy =>
      $(← validN ih n y (← `(Nat.lt_of_le_of_lt (ExactJSON.Derive.depth_optEnc $hy) $d))))
  | .prod a b, x, d => do
    `(ExactJSON.Derive.valid_prodEnc
      $(← validN ih a (← `(Prod.fst $x)) (← `(Nat.lt_of_le_of_lt ExactJSON.Derive.depth_prodEnc₁ $d)))
      $(← validN ih b (← `(Prod.snd $x)) (← `(Nat.lt_of_le_of_lt ExactJSON.Derive.depth_prodEnc₂ $d))))

def coverN (ih ihk : Term) : Nest → Term → Term → TermElabM Term
  | .self, x, d => `($ih $x $d)
  | .closed, x, _ => `(ExactJSON.Derive.covers_view $x)
  | .array n, _, d => do
    let y ← fresh `y
    let hy ← fresh `hy
    `(ExactJSON.Derive.covers_arrEnc fun $y $hy =>
      $(← coverN ih ihk n y (← `(Nat.lt_of_le_of_lt (ExactJSON.Derive.depth_arrEnc $hy) $d))))
  | .list n, _, d => do
    let y ← fresh `y
    let hy ← fresh `hy
    `(ExactJSON.Derive.covers_listEnc fun $y $hy =>
      $(← coverN ih ihk n y (← `(Nat.lt_of_le_of_lt (ExactJSON.Derive.depth_listEnc $hy) $d))))
  | .option n, _, d => do
    let y ← fresh `y
    let hy ← fresh `hy
    `(ExactJSON.Derive.covers_optEnc (fun $y $hy =>
      $(← coverN ih ihk n y (← `(Nat.lt_of_le_of_lt (ExactJSON.Derive.depth_optEnc $hy) $d)))) $(← keepsN ihk n))
  | .prod a b, x, d => do
    `(ExactJSON.Derive.covers_prodEnc
      $(← coverN ih ihk a (← `(Prod.fst $x)) (← `(Nat.lt_of_le_of_lt ExactJSON.Derive.depth_prodEnc₁ $d)))
      $(← coverN ih ihk b (← `(Prod.snd $x)) (← `(Nat.lt_of_le_of_lt ExactJSON.Derive.depth_prodEnc₂ $d))))

private def rflPat : Ident := mkIdent `rfl

private def seqOf (tacs : Array (TSyntax `tactic)) : TermElabM (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
  `(tacticSeq| $tacs*)

private def destructChain (order : Array Nat) (hr : Ident) :
    TermElabM (Array (TSyntax `tactic) × Array Ident × Array Ident × Array Ident) := do
  let es ← order.mapM fun _ => fresh `e
  let as ← order.mapM fun _ => fresh `a
  let hs ← order.mapM fun _ => fresh `h
  let mut tacs := #[]
  let mut cur := hr
  for k in (Array.range order.size).reverse do
    let g ← fresh `g
    let next ← fresh `h
    let hb ← fresh `hb
    tacs := tacs.push (← `(tactic| obtain ⟨$g:ident, $(es[k]!):ident, $(as[k]!):ident, $next:ident, $(hs[k]!):ident,
      $hb:ident⟩ := ExactJSON.Derive.Rd.ap_ok $cur))
    tacs := tacs.push (← `(tactic| subst $hb:ident))
    cur := next
  let hb ← fresh `hb
  let hes ← fresh `hes
  tacs := tacs.push (← `(tactic| obtain ⟨$hb:ident, $hes:ident⟩ := ExactJSON.Derive.Rd.pure_ok $cur))
  tacs := tacs.push (← `(tactic| subst $hb:ident $hes:ident))
  return (tacs, es, as, hs)

private def nilTacs (es : Array Ident) (hlen : Ident) : TermElabM (Array (TSyntax `tactic)) := do
  let hnil ← fresh `hnil
  let esTerms : Array Term := es.map (⟨·.raw⟩)
  return #[← `(tactic| have $hnil:ident := ExactJSON.Derive.nil_of_length (l := [$esTerms,*]) $hlen),
    ← `(tactic| subst $hnil:ident)]

private def recordForward (fields : Array Fld) (order : Array Nat) (useOpt : Bool)
    (lawfulOf : Fld → Bool → TermElabM Term) (name schema views sorted ok : Term) (wrap : Term → TermElabM Term)
    (pre : Array (TSyntax `tactic)) : TermElabM (Array (TSyntax `tactic)) := do
  let es ← fresh `es
  let rest ← fresh `rest
  let hf ← fresh `hf
  let hlen ← fresh `hlen
  let hr ← fresh `hr
  let (chain, eIds, _, hIds) ← destructChain order hr
  let mut seen ← `(ExactJSON.Derive.seeAll_nil)
  for k in (Array.range order.size).reverse do
    let f := fields[order[k]!]!
    let fact ← if f.const?.isSome then `(ExactJSON.Derive.req_view_const $(hIds[k]!))
      else if useOpt && f.optional then `(ExactJSON.Derive.opt_view $(hIds[k]!) $(← lawfulOf f useOpt))
      else `(ExactJSON.Derive.req_view $(hIds[k]!) $(← lawfulOf f useOpt))
    seen ← `(ExactJSON.Derive.seeAll_cons $fact $seen)
  let body ← `((ExactJSON.Derive.keepWith_of_fields (name := $name) (schema := $schema) (views := $views) rfl $sorted
    $hf).trans (congrArg (ExactJSON.Derive.record $schema) $seen))
  return #[← `(tactic| obtain ⟨$es:ident, $rest:ident, $hf:ident, $hlen:ident, $hr:ident⟩ := $ok)] ++ chain ++
    (← nilTacs eIds hlen) ++ pre ++ #[← `(tactic| exact $(← wrap body))]

private def readsWith (lam : Term) (values : Array Term) (facts : Array Term) : TermElabM Term := do
  let mut t ← `(ExactJSON.Derive.Reads.pure (b := $lam))
  let mut done : Array Term := #[]
  for k in [0:values.size] do
    let g ← if done.isEmpty then pure lam else `($lam $done*)
    t ← `(ExactJSON.Derive.Reads.ap (g := $g) (a := $(values[k]!)) $t $(facts[k]!))
    done := done.push values[k]!
  return t

private def recordBackward (fields : Array Fld) (order : Array Nat) (useOpt : Bool)
    (lawfulOf : Fld → Bool → TermElabM Term) (name schema views sorted fits entries : Term) (hw : Ident) (lam r : Term)
    (values : Array Term) (wrap : Term → TermElabM Term) : TermElabM (Array (TSyntax `tactic)) := do
  let es ← fresh `es
  let hf ← fresh `hf
  let hs ← fresh `hs
  let mut tacs := #[← `(tactic| obtain ⟨$es:ident, $hf:ident, $hs:ident⟩ := ExactJSON.Derive.fields_of_keepWith
    (name := $name) (schema := $schema) (views := $views) (es0 := $entries) rfl $sorted $fits $hw)]
  let mut facts := #[]
  for k in [0:order.size] do
    let e ← fresh `e
    let es' ← fresh `es
    let hv ← fresh `hv
    tacs := tacs.push (← `(tactic| obtain ⟨$e:ident, $es':ident, $rflPat:ident, $hv:ident, $hs:ident⟩ :=
      ExactJSON.Derive.seeAll_cons_inv $hs))
    let f := fields[order[k]!]!
    let fact ← if f.const?.isSome then `(ExactJSON.Derive.req_see_const $hv)
      else if useOpt && f.optional then `(ExactJSON.Derive.opt_see $hv $(← lawfulOf f useOpt))
      else `(ExactJSON.Derive.req_see $hv $(← lawfulOf f useOpt))
    facts := facts.push fact
  tacs := tacs.push (← `(tactic| obtain $rflPat:ident := ExactJSON.Derive.seeAll_nil_inv $hs))
  let reads ← readsWith lam values facts
  tacs := tacs.push (← `(tactic| exact $(← wrap (← `(ExactJSON.Derive.decodeFields_of_fields (r := $r) $hf $reads)))))
  return tacs

def mkLawfulValueCmds (style : SumStyle) (declName : Name) : TermElabM (Array Command) := do
  let indVal ← getConstInfoInduct declName
  checkType indVal
  let auxTo := auxName declName "toValue"
  let auxStep := auxName declName "step"
  let auxIff := auxName declName "fromValue_iff"
  let auxRT := auxName declName "fromValue_toValue"
  let auxPart := auxName declName "view_part"
  let auxViewEq := auxName declName "view_eq"
  let ps ← params indVal
  let binders ← instBinders ps [``ToValue, ``FromValue, ``LawfulValue]
  let instName := mkIdent (← mkInstName ``LawfulValue declName)
  let env ← getEnv
  let x ← fresh `x
  let w ← fresh `w
  let h ← fresh `h
  let hw ← fresh `hw
  let ih ← fresh `ih
  let ihv ← fresh `ihv
  let ihk ← fresh `ihk
  let view ← fresh `view
  let decode ← fresh `decode
  let a ← fresh `a
  let lawfulField : Term := ⟨mkIdent ``ExactJSON.LawfulValue.fromValue_iff⟩
  let lawfulOf (f : Fld) (useOpt : Bool) : TermElabM Term :=
    if let some k := f.const? then `(ExactJSON.Derive.lawful_const $(strLit k)) else
    match f.nestAt useOpt with
    | some n => lawN ihv ihk n
    | none => pure lawfulField
  let fieldPart (h : Option Ident) (f : Fld) (useOpt : Bool) : TermElabM Term :=
    if f.const?.isSome then `(fun u _ => ExactJSON.Value.Part.refl u) else
    match f.nestAt useOpt, h with
    | some n, some h => partsN h n
    | _, _ => `(fun u _ => ExactJSON.LawfulValue.view_part u)
  let chainPart (h : Option Ident) (fields : Array Fld) (order : Array Nat) (useOpt : Bool) : TermElabM Term := do
    let mut t ← `(ExactJSON.Derive.PartsBelow.nil)
    for i in order.reverse do
      t ← `(ExactJSON.Derive.PartsBelow.cons $(← fieldPart h fields[i]! useOpt) $t)
    return t
  let entryFact (f : Fld) (useOpt : Bool) (acc : Term) (depth : TermElabM Term) (depthSome : Term → TermElabM Term) :
      TermElabM Term :=
    if let some k := f.const? then `(ExactJSON.Derive.req_some (ExactJSON.Derive.constRead_self $(strLit k))) else
    match f.nestAt useOpt, useOpt && f.optional with
    | none, true => `(ExactJSON.Derive.opt_map ExactJSON.LawfulValue.fromValue_toValue $acc)
    | none, false => `(ExactJSON.Derive.req_some (ExactJSON.LawfulValue.fromValue_toValue $acc))
    | some n, false => do `(ExactJSON.Derive.req_some $(← rtN ih n acc (← depth)))
    | some n, true => do
      let b ← fresh `b
      let hb ← fresh `hb
      `(ExactJSON.Derive.opt_map_of fun $b $hb => $(← rtN ih n b (← depthSome hb)))
  let rawFact (f : Fld) (acc : Term) (depth : TermElabM Term) : TermElabM Term :=
    match f.nest with
    | some n => do rtN ih n acc (← depth)
    | none => `(ExactJSON.LawfulValue.fromValue_toValue $acc)
  let entryValid (f : Fld) (useOpt : Bool) (acc : Term) (depth : TermElabM Term) (depthSome : Term → TermElabM Term)
      (t : Term) : TermElabM Term :=
    if f.const?.isSome then `(ExactJSON.Derive.AllValid.some rfl $t) else
    match f.nestAt useOpt, useOpt && f.optional with
    | none, true => `(ExactJSON.Derive.AllValid.map ExactJSON.LawfulValue.toValue_valid $acc $t)
    | none, false => `(ExactJSON.Derive.AllValid.some (ExactJSON.LawfulValue.toValue_valid $acc) $t)
    | some n, false => do `(ExactJSON.Derive.AllValid.some $(← validN ih n acc (← depth)) $t)
    | some n, true => do
      let b ← fresh `b
      let hb ← fresh `hb
      `(ExactJSON.Derive.AllValid.map_of (fun $b $hb => $(← validN ih n b (← depthSome hb))) $t)
  let rawValid (f : Fld) (acc : Term) (depth : TermElabM Term) : TermElabM Term :=
    match f.nest with
    | some n => do validN ih n acc (← depth)
    | none => `(ExactJSON.LawfulValue.toValue_valid $acc)
  let keepsSelf ← `(fun $w => ($auxPart $w).null_iff)
  let entryCover (f : Fld) (useOpt : Bool) (acc : Term) (depth : TermElabM Term)
      (depthSome : Term → TermElabM Term) : TermElabM Term :=
    if f.const?.isSome then `(ExactJSON.Derive.coverEntry_some (ExactJSON.Derive.covers_id _)) else
    match f.nestAt useOpt, useOpt && f.optional with
    | none, true => `(ExactJSON.Derive.coverEntry_map fun b _ => ExactJSON.Derive.covers_view b)
    | none, false => `(ExactJSON.Derive.coverEntry_some (ExactJSON.Derive.covers_view $acc))
    | some n, false => do `(ExactJSON.Derive.coverEntry_some $(← coverN ih keepsSelf n acc (← depth)))
    | some n, true => do
      let b ← fresh `b
      let hb ← fresh `hb
      `(ExactJSON.Derive.coverEntry_map fun $b $hb => $(← coverN ih keepsSelf n b (← depthSome hb)))
  let rawCover (f : Fld) (acc : Term) (depth : TermElabM Term) : TermElabM Term :=
    match f.nest with
    | some n => do coverN ih keepsSelf n acc (← depth)
    | none => `(ExactJSON.Derive.covers_view $acc)
  let chainCover (fields : Array Fld) (order : Array Nat) (useOpt : Bool) (accOf' : Nat → Term)
      (depth : Nat → TermElabM Term) (depthSome : Nat → Term → TermElabM Term) : TermElabM Term := do
    let mut t ← `(ExactJSON.Derive.CoverSlots.nil)
    for i in order.reverse do
      t ← `(ExactJSON.Derive.CoverSlots.cons $(← entryCover fields[i]! useOpt (accOf' i) (depth i) (depthSome i)) $t)
    return t
  let itemsCover (fields : Array Fld) (accOf' : Nat → Term) (depth : Nat → TermElabM Term) : TermElabM Term := do
    let mut t ← `(ExactJSON.Derive.CoverItems.nil)
    for i in (Array.range fields.size).reverse do
      t ← `(ExactJSON.Derive.CoverItems.cons $(← rawCover fields[i]! (accOf' i) (depth i)) $t)
    return t
  let mkCmds (iff rt viewPart viewMax valid : Term) : TermElabM (Array Command) := do
    return #[
      ← `(theorem $auxIff:ident $binders:bracketedBinder* ($x : $(ps.indType)) ($w : ExactJSON.Value) :
        ExactJSON.fromValue? $w = .ok $x ↔ ExactJSON.FromValue.view (α := $(ps.indType)) $w = ExactJSON.toValue $x :=
        $iff),
      ← `(theorem $auxRT:ident $binders:bracketedBinder* ($x : $(ps.indType)) :
        ExactJSON.fromValue? (ExactJSON.toValue $x) = .ok $x := $rt),
      ← `(theorem $auxPart:ident $binders:bracketedBinder* ($w : ExactJSON.Value) :
        (ExactJSON.FromValue.view (α := $(ps.indType)) $w).Part $w := $viewPart $w),
      ← `(instance $instName:ident $binders:bracketedBinder* : ExactJSON.LawfulValue $(ps.indType) where
        fromValue_iff := $auxIff
        view_toValue := fun $x => ($auxIff $x _).mp ($auxRT $x)
        view_part := $auxPart
        view_max := $viewMax
        toValue_valid := $valid)]
  let idView ← `(id)
  let viewSelfT ← `(ExactJSON.FromValue.view (α := $(ps.indType)))
  if isStructure env declName then
    let fields ← structFields indVal
    let order := keyOrder fields
    let lam ← structLambda fields ps.indType
    let schema ← schemaTerm fields
    let sorted ← keysSorted (sortedKeys fields)
    let name := typeLabel declName
    let fits ← fitsTerm fields order
    if !fields.any (·.recursive) then
      let access ← (Array.range fields.size).mapM fun i => `($x.$(mkIdent fields[i]!.name):ident)
      let b ← if fields.isEmpty then pure lam else `($lam $(order.map (access[·]!))*)
      let none' : TermElabM Term := `(rfl)
      let reads ← readsTerm lam order (fun i => entryFact fields[i]! true access[i]! none' fun _ => none') (access[·]!)
      let valid ← allValidTerm order fun i t => entryValid fields[i]! true access[i]! none' (fun _ => none') t
      let r ← readerTerm fields lam (fun _ _ => `(ExactJSON.fromValue?)) true (fields[·]!.key) order
      let es ← order.mapM fun i => entryTerm auxTo false fields[i]! access[i]!
      let views ← viewChain fields lam ps.indType true (fields[·]!.key) order idView
      let fwd ← recordForward fields order true (fun _ _ => pure lawfulField) name schema views sorted
        (← `(ExactJSON.Derive.decodeFields_ok (name := $name) (schema := $schema) (r := $r) (v := $w) (b := $x) $h)) pure
        #[]
      let bwd ← recordBackward fields order true (fun _ _ => pure lawfulField) name schema views sorted fits
        (← `([$es,*])) hw lam r (order.map (access[·]!)) pure
      let iff ← `(⟨fun $h => by $(← seqOf fwd), fun $hw => by $(← seqOf bwd)⟩)
      let rt ← `(ExactJSON.Derive.decodeFields_record (name := $name) (schema := $schema) (es := [$es,*]) (r := $r)
        (b := $b) $sorted $fits $reads)
      let validT ← `(fun $x => ExactJSON.Derive.valid_record (schema := $schema) $sorted $valid)
      let viewPart ← `(fun $w => ExactJSON.Derive.keepWith_partBelow $(← chainPart none fields order true))
      let viewMax ← `(fun $x => ExactJSON.Derive.record_covers (schema := $schema) (es := [$es,*]) (views := $views)
        (ExactJSON.nodup_of_increase $sorted)
        $(← chainCover fields order true (access[·]!) (fun _ => `(rfl)) (fun _ _ => `(rfl))))
      return ← mkCmds iff rt viewPart viewMax validT
    let ctor := (← ctorsOf indVal)[0]!
    let vars ← fields.mapM fun _ => fresh `a
    let pat ← ctorPattern indVal ctor vars
    let acc : Array Term := vars.map (⟨·.raw⟩)
    let unfold := unfoldName declName ctor
    let b ← if fields.isEmpty then pure lam else `($lam $(order.map (acc[·]!))*)
    let r ← readerTerm fields lam (readerOf ⟨decode⟩) true (fields[·]!.key) order
    let es ← order.mapM fun i => entryTerm auxTo false fields[i]! acc[i]!
    let self ← fresh `self
    let sv ← fresh `v
    let vstep ← `(fun $self $sv => ExactJSON.Value.keepWith
      $(← viewChain fields lam ps.indType true (fields[·]!.key) order self) $sv)
    let views ← viewChain fields lam ps.indType true (fields[·]!.key) order view
    let depth (i : Nat) : TermElabM Term := do
      `(ExactJSON.Derive.depth_record $fits $(← memTerm (order.idxOf i)))
    let depthSome (i : Nat) (hb : Term) : TermElabM Term := do
      `(ExactJSON.Derive.depth_record $fits (ExactJSON.Derive.mem_of_map_some $hb $(← memTerm (order.idxOf i))))
    let reads ← readsTerm lam order (fun i => entryFact fields[i]! true acc[i]! (depth i) (depthSome i)) (acc[·]!)
    let valid ← allValidTerm order fun i t => entryValid fields[i]! true acc[i]! (depth i) (depthSome i) t
    let unfoldTac ← `(tactic| rw [$unfold:ident])
    let fwd ← recordForward fields order true lawfulOf name schema views sorted
      (← `(ExactJSON.Derive.decodeFields_ok (name := $name) (schema := $schema) (r := $r) (v := $w) $h)) pure #[unfoldTac]
    let bwd ← recordBackward fields order true lawfulOf name schema views sorted fits (← `([$es,*])) hw lam r
      (order.map (acc[·]!)) pure
    let bwdAlt ← `(matchAltExpr| | $pat:term, $hw:ident => by
      $(← seqOf (#[← `(tactic| rw [$unfold:ident] at $hw:ident)] ++ bwd)))
    let iff ← `(ExactJSON.Derive.fix_iff $auxStep $vstep $auxTo (fun $a => ExactJSON.NotNull.toValue_ne_null $a)
      (fun $a => match $a:ident with | $pat:term => by rw [$unfold:ident]; exact ExactJSON.Derive.record_ne_boolean)
      (fun $decode $view $ihv $ihk $a $w => ⟨fun $h => by $(← seqOf fwd),
        fun $hw => match $a:ident, $hw:ident with $bwdAlt:matchAlt⟩)
      (fun _ => ExactJSON.Derive.keeps_keepWith _) $x $w)
    let rt ← `(ExactJSON.Derive.fix_ok $auxStep $auxTo (fun $decode $a $ih => match $a:ident with
      | $pat:term => by
        rw [$unfold:ident] at $ih:ident ⊢
        exact ExactJSON.Derive.decodeFields_record (name := $name) (schema := $schema) (es := [$es,*]) (r := $r)
          (b := $b) $sorted $fits $reads) $x)
    let validT ← `(ExactJSON.Derive.valid_of_depth $auxTo (fun $a $ih => match $a:ident with
      | $pat:term => by
        rw [$unfold:ident] at $ih:ident ⊢
        exact ExactJSON.Derive.valid_record (schema := $schema) $sorted $valid))
    let pself ← fresh `self
    let pv ← fresh `v
    let ph ← fresh `h
    let viewPart ← `(ExactJSON.Derive.fixView_part (step := $vstep)
      (fun $pself $pv $ph => ExactJSON.Derive.keepWith_partBelow (v := $pv) $(← chainPart (some ph) fields order true)))
    let viewsM ← viewChain fields lam ps.indType true (fields[·]!.key) order viewSelfT
    let cu ← fresh `u
    let chu ← fresh `hu
    let viewMax ← `(fun $x => ExactJSON.Derive.covers_of_depth $auxTo $viewSelfT
      (fun $a $ih => match $a:ident with
        | $pat:term => by
          rw [$unfold:ident] at $ih:ident ⊢
          exact fun $cu $chu => by
            rw [$auxViewEq:ident $cu]
            exact ExactJSON.Derive.record_covers (schema := $schema) (es := [$es,*]) (views := $viewsM)
              (ExactJSON.nodup_of_increase $sorted) $(← chainCover fields order true (acc[·]!) depth depthSome) $cu $chu)
      $x)
    return ← mkCmds iff rt viewPart viewMax validT
  let ctors ← styledCtors indVal style
  let wf := isWF env indVal (ctors.flatMap (·.fields))
  let sorted := sortByKey ctors (·.tag)
  let tags := sorted.map (strLit ·.tag)
  let hn ← fresh `hn
  let wrapT ← wrapTerm style
  let unitT ← `(())
  let accOf (c : Ctor) (vars : Array Ident) (i : Nat) : Term :=
    if c.fields[i]!.const?.isSome then unitT else ⟨vars[i]!.raw⟩
  let tfB : Bool := match style with
    | .adjacent t c => tagFirst t c
    | _ => true
  let tfT ← boolLit tfB
  let pairSorted : TermElabM Term := match style with
    | .adjacent t c => keysSorted (if tfB then #[t, c] else #[c, t])
    | _ => `(rfl)
  let tcArgs : TermElabM (Term × Term) := match style with
    | .adjacent t c => return (strLit t, strLit c)
    | _ => return (strLit "", strLit "")
  let htcT : TermElabM Term := do
    let (tT, cT) ← tcArgs
    `(ExactJSON.Derive.ne_of_adjacent (tag := $tT) (content := $cT) (tagFirst := $tfT) $(← pairSorted))
  let depthOf (ctor : Ctor) (i : Nat) : TermElabM Term := do
    match style, ctor.shape with
    | .external, .noArgs | .external, .single => `(ExactJSON.Derive.depth_ofTag_some)
    | .external, .positional => `(ExactJSON.Derive.depth_ofTag_array $(← memTerm i))
    | .external, .named =>
      let order := keyOrder ctor.fields
      `(ExactJSON.Derive.depth_ofTag_record $(← fitsTerm ctor.fields order) $(← memTerm (order.idxOf i)))
    | .adjacent _ _, .noArgs | .adjacent _ _, .single => `(ExactJSON.Derive.depth_adjWrap_some)
    | .adjacent _ _, .positional => `(ExactJSON.Derive.depth_adjWrap_array $(← memTerm i))
    | .adjacent _ _, .named =>
      let order := keyOrder ctor.fields
      `(ExactJSON.Derive.depth_adjWrap_record $(← fitsTerm ctor.fields order) $(← memTerm (order.idxOf i)))
    | _, _ =>
      let order := keyOrder ctor.fields
      `(ExactJSON.Derive.depth_record $(← fitsTerm ctor.fields order) $(← memTerm (order.idxOf i)))
  let depthSomeOf (ctor : Ctor) (i : Nat) (hb : Term) : TermElabM Term := do
    let order := keyOrder ctor.fields
    let fits ← fitsTerm ctor.fields order
    let mem ← `(ExactJSON.Derive.mem_of_map_some $hb $(← memTerm (order.idxOf i)))
    match style with
    | .external => `(ExactJSON.Derive.depth_ofTag_record $fits $mem)
    | .adjacent _ _ => `(ExactJSON.Derive.depth_adjWrap_record $fits $mem)
    | _ => `(ExactJSON.Derive.depth_record $fits $mem)
  let readField : Fld → Bool → TermElabM Term := readerOf ⟨decode⟩
  let unfoldPre (c : Ctor) (hyps : Array Ident) (goal : Bool := true) : TermElabM (Array (TSyntax `tactic)) := do
    if !wf then return #[]
    let u := unfoldName declName c
    match hyps[0]?, goal with
    | none, _ => return #[← `(tactic| rw [$u:ident])]
    | some hyp, true => return #[← `(tactic| rw [$u:ident] at $hyp:ident ⊢)]
    | some hyp, false => return #[← `(tactic| rw [$u:ident] at $hyp:ident)]
  let splitAt (c : Ctor) (vars : Array Ident) (key : String) : TermElabM (Term × Term × Term × Term) := do
    let order := keyOrder c.fields
    let pos := (order.findIdx? (c.fields[·]!.key == key)).getD 0
    let keys (is : Array Nat) : TermElabM Term := do
      let elems ← is.mapM fun i => do
        let f := c.fields[i]!
        `(($(strLit f.key), $(← boolLit f.optional)))
      `([$elems,*])
    let entries (is : Array Nat) : TermElabM Term := do
      let elems ← is.mapM fun i => entryTerm auxTo false c.fields[i]! (accOf c vars i)
      `([$elems,*])
    let before := order.extract 0 pos
    let after := order.extract (pos + 1) order.size
    return (← keys before, ← entries before, ← keys after, ← entries after)
  let tagOfRecord (c : Ctor) (vars : Array Ident) : TermElabM Term := do
    let .internal t := style | throwError "not internally tagged"
    let (pre, epre, post, epost) ← splitAt c vars t
    `(ExactJSON.Derive.tagOf_record (pre := $pre) (epre := $epre) (post := $post) (epost := $epost) rfl (by decide))
  let repeatsRecord (c : Ctor) (vars : Array Ident) : TermElabM Term := do
    let .internal t := style | throwError "not internally tagged"
    let (pre, epre, post, epost) ← splitAt c vars t
    `(ExactJSON.Derive.repeats_record (pre := $pre) (epre := $epre) (post := $post) (epost := $epost) rfl (by decide)
      (by decide))
  let onlyTagProof (c : Ctor) (vars : Array Ident) : TermElabM Term := do
    let kp ← kindProof c vars
    let j := (sorted.findIdx? (·.name == c.name)).getD 0
    let falseAt (i : Nat) : TermElabM Term := match sorted[i]!.test?, c.shape with
      | some (true, _), _ => `(ExactJSON.Derive.kindIs_false $kp (by decide))
      | some (false, _), .named => `(ExactJSON.Derive.hasKey_record_absent (by decide))
      | some (false, _), _ => `(ExactJSON.Derive.hasKey_of_kind $kp (by decide))
      | none, _ => throwError "constructor `{sorted[i]!.name}` has no test"
    let mut anyF ← `(ExactJSON.Derive.any_nil_false _)
    for i in ((List.range sorted.size).filter (· > j)).reverse do
      anyF ← `(ExactJSON.Derive.any_cons_false $(← falseAt i) $anyF)
    let trueT ← match c.test? with
      | some (true, _) => `(ExactJSON.Derive.kindIs_true $kp)
      | some (false, r) => do
        let (pre, epre, post, epost) ← splitAt c vars r
        let ri := ((keyOrder c.fields).find? (c.fields[·]!.key == r)).getD 0
        let rv ← itemTerm auxTo false c.fields[ri]! (accOf c vars ri)
        `(ExactJSON.Derive.hasKey_record_present (v := $rv) (pre := $pre) (epre := $epre) (post := $post)
            (epost := $epost) rfl (by decide))
      | none => throwError "constructor `{c.name}` has no test"
    let mut proof ← `(ExactJSON.Derive.onlyTag_cons_true $trueT $anyF)
    for i in (List.range j).reverse do
      proof ← `((ExactJSON.Derive.onlyTag_cons_false $(← falseAt i)).trans $proof)
    return proof
  let selfView : Term := if indVal.isRec then ⟨view⟩ else idView
  let altsList ← `([$(← sorted.mapM fun c => decodeAlt c readField),*])
  let viewsList ← altViews sorted ps.indType selfView
  let casesList ← caseLists sorted ps.indType selfView
  let testsT ← if style matches .untagged then testsTerm sorted else `([])
  let nodupT ← `(ExactJSON.nodup_of_increase $hn)
  let readT : TermElabM Term := match style with
    | .adjacent t c => `(ExactJSON.Derive.adjRead $(strLit t) $(strLit c) $tfT)
    | .internal t => `(ExactJSON.Derive.intRead $(strLit t))
    | _ => `(ExactJSON.Derive.untRead $testsT)
  let seeT : TermElabM Term := match style with
    | .adjacent t c => `(ExactJSON.Value.keepAdjacent $(strLit t) $(strLit c) $viewsList)
    | .internal t => `(ExactJSON.Value.keepTagged $(strLit t) $casesList)
    | _ => `(ExactJSON.Value.keepUnique (ExactJSON.Derive.ucases $testsT $viewsList))
  let chainPart' (h : Option Ident) (c : Ctor) : TermElabM Term :=
    chainPart h c.fields (keyOrder c.fields) true
  let utestsT : TermElabM Term := do
    let mut t ← `(ExactJSON.Derive.UTests.nil)
    for c in sorted.reverse do
      let part ← match c.shape with
        | .single => `(fun w => ExactJSON.Derive.firstView_partBelow (n := w.depth + 1)
            $(← chainPart none c.fields #[0] false) w (Nat.lt_succ_self _))
        | .positional => `(fun w => ExactJSON.Derive.itemsView_partBelow
            $(← chainPart none c.fields (Array.range c.fields.size) false))
        | _ => `(fun w => ExactJSON.Derive.keepWith_partBelow $(← chainPart' none c))
      let (mono, keep) ← match c.test? with
        | some (true, k) => do
          let kk := mkIdent (`ExactJSON.Value.Kind ++ .mkSimple k)
          pure (← `(ExactJSON.Derive.kindIs_mono $kk), ← `(ExactJSON.Derive.kindIs_keep $kk $part))
        | some (false, r) => do pure (← `(ExactJSON.Derive.hasKey_mono $(strLit r)), ← `(ExactJSON.Derive.hasKey_keepWith rfl))
        | none => throwError "constructor `{c.name}` has no test"
      t ← `(ExactJSON.Derive.UTests.cons $mono $keep $part $t)
    return t
  let tagCasesT : TermElabM Term := do
    let mut t ← `(ExactJSON.Derive.TagCases.nil)
    for _ in sorted do
      t ← `(ExactJSON.Derive.TagCases.cons rfl $t)
    return t
  let roundTrip (ctor : Ctor) (vars : Array Ident) : TermElabM Term := do
    let j := (sorted.findIdx? (·.name == ctor.name)).getD 0
    let alts ← sorted.mapM fun c => decodeAlt c readField
    let payloadT ← ctorPayload auxTo false ctor vars
    let head ← match style with
      | .external =>
        `(tactic| refine (ExactJSON.Derive.decodeTagged_ofTag (alts := [$alts,*]) (n := $(strLit ctor.tag))
          (p := $payloadT) (alt := $(← decodeAltBody ctor readField))
          (by exact ExactJSON.nodup_of_increase $hn) (by exact $(← memTerm j))).trans ?_)
      | _ => do
        let hr ← match style with
          | .adjacent t c => `(ExactJSON.Derive.adjRead_wrap $(strLit t) $(strLit c) $tfT $(strLit ctor.tag) $payloadT)
          | .internal _ => `(ExactJSON.Derive.intRead_wrap $(← repeatsRecord ctor vars) $(← tagOfRecord ctor vars))
          | _ => `(ExactJSON.Derive.untRead_wrap $(← onlyTagProof ctor vars))
        `(tactic| refine (ExactJSON.Derive.decodeWith_ofTag (read := $(← readT)) (alts := [$alts,*])
          (alt := $(← decodeAltBody ctor readField)) $hr
          (by exact ExactJSON.nodup_of_increase $hn) (by exact $(← memTerm j))).trans ?_)
    let payload ← match ctor.shape with
      | .noArgs => `(ExactJSON.Derive.noArgs_none)
      | .single => do
        `(ExactJSON.Derive.withPayload_map (f := $(← ctorLambda ctor #[0]))
          $(← rawFact ctor.fields[0]! ⟨vars[0]!.raw⟩ (depthOf ctor 0)))
      | .positional => do
        let order := Array.range ctor.fields.size
        let lam ← ctorLambda ctor order
        let b ← `($lam $(order.map (fun i => (⟨vars[i]!.raw⟩ : Term)))*)
        let r ← readerTerm ctor.fields lam readField false (fun i => s!"[{i}]") order
        let xs ← order.mapM fun i => itemTerm auxTo false ctor.fields[i]! ⟨vars[i]!.raw⟩
        `(ExactJSON.Derive.withPayload_items (xs := [$xs,*]) (r := $r) (b := $b) rfl
          $(← readsTerm lam order (fun i => entryFact ctor.fields[i]! false ⟨vars[i]!.raw⟩ (depthOf ctor i) fun _ => `(rfl))
            (fun i => ⟨vars[i]!.raw⟩)))
      | .named => do
        let order := keyOrder ctor.fields
        let lam ← ctorLambda ctor order
        let b ← `($lam $(order.map (accOf ctor vars))*)
        let r ← readerTerm ctor.fields lam readField true (ctor.fields[·]!.key) order
        let es ← order.mapM fun i => entryTerm auxTo false ctor.fields[i]! (accOf ctor vars i)
        `(ExactJSON.Derive.withPayload_fields (name := $(strLit ctor.tag)) (schema := $(← schemaTerm ctor.fields))
          (es := [$es,*]) (r := $r) (b := $b) $(← keysSorted (sortedKeys ctor.fields))
          $(← fitsTerm ctor.fields order)
          $(← readsTerm lam order (fun i => entryFact ctor.fields[i]! true (accOf ctor vars i) (depthOf ctor i)
            (depthSomeOf ctor i)) (accOf ctor vars)))
    let pre ← unfoldPre ctor #[ih]
    `(by $(← seqOf (pre ++ #[head, ← `(tactic| exact $payload)])))
  let validity (ctor : Ctor) (vars : Array Ident) : TermElabM Term := do
    let v (i : Nat) := rawValid ctor.fields[i]! ⟨vars[i]!.raw⟩ (depthOf ctor i)
    let pv ← match ctor.shape with
      | .noArgs => pure none
      | .single => some <$> v 0
      | .positional => do
        let mut t ← `(ExactJSON.Derive.itemsValid_nil)
        for i in (Array.range ctor.fields.size).reverse do
          t ← `(ExactJSON.Derive.itemsValid_cons $(← v i) $t)
        some <$> `(ExactJSON.Derive.valid_array $t)
      | .named => do
        let order := keyOrder ctor.fields
        some <$> `(ExactJSON.Derive.valid_record (schema := $(← schemaTerm ctor.fields))
          $(← keysSorted (sortedKeys ctor.fields))
          $(← allValidTerm order fun i t => entryValid ctor.fields[i]! true (accOf ctor vars i) (depthOf ctor i)
            (depthSomeOf ctor i) t))
    let t ← match style, pv with
      | .external, none => `(ExactJSON.Derive.valid_ofTag_none)
      | .external, some p => `(ExactJSON.Derive.valid_ofTag_some $p)
      | .adjacent t c, none => `(ExactJSON.Derive.valid_adjWrap_none (tag := $(strLit t)) (content := $(strLit c))
          (tagFirst := $tfT) (k := $(strLit ctor.tag)))
      | .adjacent t c, some p => do
        `(ExactJSON.Derive.valid_adjWrap_some (tag := $(strLit t)) (content := $(strLit c)) (tagFirst := $tfT)
          $(← pairSorted) $p)
      | _, some p => pure p
      | _, none => throwError "constructor `{ctor.name}` has no payload"
    if wf then `(by $(← seqOf ((← unfoldPre ctor #[ih]) ++ #[← `(tactic| exact $t)]))) else pure t
  let altForward (c : Ctor) : TermElabM Term := do
    let p ← fresh `p
    let a ← fresh `a
    let ha ← fresh `h
    let tag := strLit c.tag
    let pre ← unfoldPre c #[]
    let tacs ← match c.shape with
      | .noArgs => do
        let hp ← fresh `hp
        let hb ← fresh `hb
        pure (#[← `(tactic| obtain ⟨$hp:ident, $hb:ident⟩ := ExactJSON.Derive.noArgs_ok $ha),
          ← `(tactic| subst $hp:ident $hb:ident)] ++ pre ++ #[← `(tactic| try rfl)])
      | .single => do
        let y ← fresh `y
        let hy ← fresh `hy
        let sound ← if style matches .external then
            `(ExactJSON.Derive.single_sound (k := $tag) $ha $(← lawfulOf c.fields[0]! false))
          else `(ExactJSON.Derive.single_soundW (wrap := $wrapT) (k := $tag) $ha $(← lawfulOf c.fields[0]! false))
        pure (#[← `(tactic| obtain ⟨$y:ident, $rflPat:ident, $hy:ident⟩ := $sound)] ++ pre ++
          #[← `(tactic| exact $hy)])
      | .positional => do
        let order := Array.range c.fields.size
        let v ← fresh `v
        let h1 ← fresh `h
        let es ← fresh `es
        let rest ← fresh `rest
        let hv ← fresh `hv
        let hlen ← fresh `hlen
        let hr ← fresh `hr
        let (chain, eIds, aIds, hIds) ← destructChain order hr
        let mut tacs := #[← `(tactic| obtain ⟨$v:ident, $rflPat:ident, $h1:ident⟩ := ExactJSON.Derive.withPayload_ok $ha),
          ← `(tactic| obtain ⟨$es:ident, $rest:ident, $hv:ident, $hlen:ident, $hr:ident⟩ :=
            ExactJSON.Derive.decodeItems_ok $h1)] ++ chain ++ (← nilTacs eIds hlen)
        let yIds ← order.mapM fun _ => fresh `y
        let hyIds ← order.mapM fun _ => fresh `hy
        for k in [0:order.size] do
          tacs := tacs.push (← `(tactic| obtain ⟨$(yIds[k]!):ident, $rflPat:ident, $(hyIds[k]!):ident⟩ :=
            ExactJSON.Derive.req_ok $(hIds[k]!)))
        tacs := tacs.push (← `(tactic| subst $hv:ident))
        let mut items ← `(ExactJSON.Derive.mapItems_nil)
        for k in (Array.range order.size).reverse do
          items ← `(ExactJSON.Derive.mapItems_cons (($(← lawfulOf c.fields[k]! false) $(aIds[k]!) $(yIds[k]!)).mp
            $(hyIds[k]!)) $items)
        tacs := tacs ++ pre
        tacs := tacs.push (← `(tactic| exact congrArg
          (fun q => $wrapT ($tag, some (ExactJSON.Value.array ⟨q⟩))) $items))
        pure tacs
      | .named => do
        let order := keyOrder c.fields
        let lam ← ctorLambda c order
        let r ← readerTerm c.fields lam readField true (c.fields[·]!.key) order
        let schema ← schemaTerm c.fields
        let cviews ← viewChain c.fields lam ps.indType true (c.fields[·]!.key) order selfView
        let v ← fresh `v
        let h1 ← fresh `h
        let rest ← recordForward c.fields order true lawfulOf tag schema cviews (← keysSorted (sortedKeys c.fields))
          (← `(ExactJSON.Derive.decodeFields_ok (name := $tag) (schema := $schema) (r := $r) (v := $v) $h1))
          (fun body => `(congrArg (fun q => $wrapT ($tag, some q)) $body)) pre
        pure (#[← `(tactic| obtain ⟨$v:ident, $rflPat:ident, $h1:ident⟩ := ExactJSON.Derive.withPayload_ok $ha)] ++ rest)
    `(fun $p $a $ha => by $(← seqOf tacs))
  let mut altsView ← if style matches .external then `(ExactJSON.Derive.AltsView.nil) else `(ExactJSON.Derive.AltsViewW.nil)
  for c in sorted.reverse do
    altsView ← if style matches .external then
        `(ExactJSON.Derive.AltsView.cons (k := $(strLit c.tag)) (alt := $(← decodeAltBody c readField))
          (f := $(← payloadView c ps.indType selfView)) $(← altForward c) $altsView)
      else
        `(ExactJSON.Derive.AltsViewW.cons (wrap := $wrapT) (k := $(strLit c.tag)) (alt := $(← decodeAltBody c readField))
          (f := $(← payloadView c ps.indType selfView)) $(← altForward c) $altsView)
  let ctorBackward (c : Ctor) (vars : Array Ident) : TermElabM Term := do
    let j := (sorted.findIdx? (·.name == c.name)).getD 0
    let p ← fresh `p
    let hp ← fresh `hp
    let perAlt ← match c.shape with
      | .noArgs => `(fun $p $hp => ExactJSON.Derive.noArgs_see $hp)
      | .single => do `(fun $p $hp => ExactJSON.Derive.single_see $hp $(← lawfulOf c.fields[0]! false))
      | .positional => do
        let order := Array.range c.fields.size
        let lam ← ctorLambda c order
        let r ← readerTerm c.fields lam readField false (fun i => s!"[{i}]") order
        let b ← `($lam $(order.map (fun i => (⟨vars[i]!.raw⟩ : Term)))*)
        let v ← fresh `v
        let hv ← fresh `hv
        let xs ← fresh `xs
        let hxs ← fresh `hxs
        let mut tacs := #[← `(tactic| obtain ⟨$v:ident, $rflPat:ident, $hv:ident⟩ := ExactJSON.Derive.some_of_map $hp),
          ← `(tactic| obtain ⟨$xs:ident, $rflPat:ident, $hxs:ident⟩ := ExactJSON.Derive.itemsView_inv $hv)]
        let yIds ← order.mapM fun _ => fresh `y
        let mut facts := #[]
        for k in [0:order.size] do
          let xs' ← fresh `xs
          let hy ← fresh `hy
          tacs := tacs.push (← `(tactic| obtain ⟨$(yIds[k]!):ident, $xs':ident, $rflPat:ident, $hy:ident, $hxs:ident⟩ :=
            ExactJSON.Derive.mapItems_cons_inv $hxs))
          facts := facts.push (← `(ExactJSON.Derive.req_some (($(← lawfulOf c.fields[k]! false) _ _).mpr $hy)))
        tacs := tacs.push (← `(tactic| obtain $rflPat:ident := ExactJSON.Derive.mapItems_nil_inv $hxs))
        let ys : Array Term := yIds.map (⟨·.raw⟩)
        let reads ← readsWith lam (order.map fun i => (⟨vars[i]!.raw⟩ : Term)) facts
        tacs := tacs.push (← `(tactic| exact ExactJSON.Derive.withPayload_items (xs := [$ys,*]) (r := $r) (b := $b) rfl
          $reads))
        `(fun $p $hp => by $(← seqOf tacs))
      | .named => do
        let order := keyOrder c.fields
        let lam ← ctorLambda c order
        let r ← readerTerm c.fields lam readField true (c.fields[·]!.key) order
        let schema ← schemaTerm c.fields
        let cviews ← viewChain c.fields lam ps.indType true (c.fields[·]!.key) order selfView
        let es ← order.mapM fun i => entryTerm auxTo false c.fields[i]! (accOf c vars i)
        let v ← fresh `v
        let hv ← fresh `hv
        let rest ← recordBackward c.fields order true lawfulOf (strLit c.tag) schema cviews
          (← keysSorted (sortedKeys c.fields)) (← fitsTerm c.fields order) (← `([$es,*])) hv lam r
          (order.map (accOf c vars)) fun t => `(ExactJSON.Derive.withPayload_of $t)
        `(fun $p $hp => by $(← seqOf (#[← `(tactic| obtain ⟨$v:ident, $rflPat:ident, $hv:ident⟩ :=
          ExactJSON.Derive.some_of_map $hp)] ++ rest)))
    let payloadT ← ctorPayload auxTo false c vars
    let core ← match style with
      | .external =>
        `(ExactJSON.Derive.decodeTagged_of_view (alts := $altsList) (views := $viewsList) (k := $(strLit c.tag))
          (alt := $(← decodeAltBody c readField)) (f := $(← payloadView c ps.indType selfView))
          (q := $payloadT) (ExactJSON.nodup_of_increase $hn) rfl $(← memTerm j) $(← memTerm j) $hw
          $perAlt)
      | _ => do
        let hof ← match style with
          | .adjacent t c => `(ExactJSON.Derive.adjRead_of_view (tag := $(strLit t)) (content := $(strLit c))
              (tagFirst := $tfT) $(← htcT))
          | .internal _ => do
            let hq ← fresh `hq
            `(fun $hq => ExactJSON.Derive.intRead_of_view $(← tagCasesT) $(← repeatsRecord c vars) $(← tagOfRecord c vars)
              (ExactJSON.Derive.mem_keys_of_mem $(← memTerm j)) $hq)
          | _ => do `(ExactJSON.Derive.untRead_of_view $(← utestsT) $nodupT $(← onlyTagProof c vars))
        `(ExactJSON.Derive.decodeWith_of_view (read := $(← readT)) (wrap := $wrapT) (see := $(← seeT))
          (alts := $altsList) (views := $viewsList) (k := $(strLit c.tag))
          (alt := $(← decodeAltBody c readField)) (f := $(← payloadView c ps.indType selfView))
          (q := $payloadT) (ExactJSON.nodup_of_increase $hn) rfl $(← memTerm j) $(← memTerm j) $hof $hw
          $perAlt)
    if wf then `(by $(← seqOf ((← unfoldPre c #[hw] false) ++ #[← `(tactic| exact $core)]))) else pure core
  let viewSelfM : Term := if indVal.isRec then viewSelfT else idView
  let viewsListM ← altViews sorted ps.indType viewSelfM
  let casesListM ← caseLists sorted ps.indType viewSelfM
  let payloadCover (c : Ctor) (vars : Array Ident) : TermElabM Term := do
    match c.shape with
    | .noArgs => `(ExactJSON.Derive.coverEntry_none)
    | .single => do `(ExactJSON.Derive.coverEntry_some $(← rawCover c.fields[0]! ⟨vars[0]!.raw⟩ (depthOf c 0)))
    | .positional => do
      `(ExactJSON.Derive.coverEntry_some (ExactJSON.Derive.items_covers
        $(← itemsCover c.fields (fun i => ⟨vars[i]!.raw⟩) (depthOf c))))
    | .named => do
      `(ExactJSON.Derive.coverEntry_some (ExactJSON.Derive.record_covers (schema := $(← schemaTerm c.fields))
        (ExactJSON.nodup_of_increase $(← keysSorted (sortedKeys c.fields)))
        $(← chainCover c.fields (keyOrder c.fields) true (accOf c vars) (depthOf c) (depthSomeOf c))))
  let payloadDirect (c : Ctor) (vars : Array Ident) : TermElabM Term := do
    match c.shape with
    | .single => rawCover c.fields[0]! ⟨vars[0]!.raw⟩ (depthOf c 0)
    | .positional => do `(ExactJSON.Derive.items_covers $(← itemsCover c.fields (fun i => ⟨vars[i]!.raw⟩) (depthOf c)))
    | .named => do
      `(ExactJSON.Derive.record_covers (schema := $(← schemaTerm c.fields))
        (ExactJSON.nodup_of_increase $(← keysSorted (sortedKeys c.fields)))
        $(← chainCover c.fields (keyOrder c.fields) true (accOf c vars) (depthOf c) (depthSomeOf c)))
    | .noArgs => throwError "constructor `{c.name}` has no payload"
  let ctorCover (c : Ctor) (vars : Array Ident) : TermElabM Term := do
    let j := (sorted.findIdx? (·.name == c.name)).getD 0
    let mem ← memTerm j
    let pv ← payloadView c ps.indType viewSelfM
    match style with
    | .external => `(ExactJSON.Derive.ofTag_covers (views := $viewsListM) (k := $(strLit c.tag)) (f := $pv)
        (ExactJSON.nodup_of_increase $hn) $mem $(← payloadCover c vars))
    | .adjacent t ct => `(ExactJSON.Derive.keepAdjacent_covers (tag := $(strLit t)) (content := $(strLit ct))
        (tagFirst := $tfT) $(← htcT) (views := $viewsListM) (k := $(strLit c.tag)) (f := $pv)
        (ExactJSON.nodup_of_increase $hn) $mem $(← payloadCover c vars))
    | .internal t => do
      let order := keyOrder c.fields
      let cvs ← viewChain c.fields (← ctorLambda c order) ps.indType true (c.fields[·]!.key) order viewSelfM
      `(ExactJSON.Derive.keepTagged_covers (tag := $(strLit t)) (cases := $casesListM) (c := $(strLit c.tag))
        (cvs := $cvs) (ExactJSON.nodup_of_increase $hn) $mem $(← tagOfRecord c vars)
        (ExactJSON.Derive.record_covers (schema := $(← schemaTerm c.fields))
          (ExactJSON.nodup_of_increase $(← keysSorted (sortedKeys c.fields)))
          $(← chainCover c.fields order true (accOf c vars) (depthOf c) (depthSomeOf c))))
    | .untagged => `(ExactJSON.Derive.keepUnique_covers $(← utestsT) $nodupT $(← onlyTagProof c vars) $mem
        $(← payloadDirect c vars))
  let mut maxAlts := #[]
  let mut rtAlts := #[]
  let mut vAlts := #[]
  let mut bwdAlts := #[]
  let mut boolAlts := #[]
  for ctor in ctors do
    let vars ← ctor.fields.mapM fun _ => fresh `a
    let pat ← ctorPattern indVal ctor vars
    rtAlts := rtAlts.push (← `(matchAltExpr| | $pat:term => $(← roundTrip ctor vars)))
    if indVal.isRec then
      let cu ← fresh `u
      let chu ← fresh `hu
      let pre ← unfoldPre ctor #[ih]
      let fin ← `(tactic| exact fun $cu $chu => by
        rw [$auxViewEq:ident $cu]
        exact $(← ctorCover ctor vars) $cu $chu)
      maxAlts := maxAlts.push (← `(matchAltExpr| | $pat:term => by $(← seqOf (pre ++ #[fin]))))
    else
      maxAlts := maxAlts.push (← `(matchAltExpr| | $pat:term => $(← ctorCover ctor vars)))
    vAlts := vAlts.push (← `(matchAltExpr| | $pat:term => $(← validity ctor vars)))
    bwdAlts := bwdAlts.push (← `(matchAltExpr| | $pat:term, $hw:ident => $(← ctorBackward ctor vars)))
    let neBool ← match style with
      | .external => `(ExactJSON.Derive.ofTag_ne_boolean _)
      | .adjacent t c => `(ExactJSON.Derive.adjWrap_ne_boolean $(strLit t) $(strLit c) $tfT _)
      | _ => `(ExactJSON.Derive.record_ne_boolean)
    let boolProof ← if wf then
        `(by $(← seqOf ((← unfoldPre ctor #[]) ++ #[← `(tactic| exact $neBool)])))
      else `(by exact $neBool)
    boolAlts := boolAlts.push (← `(matchAltExpr| | $pat:term => $boolProof))
  let payloadPart (h : Option Ident) (c : Ctor) : TermElabM Term := do
    let u ← fresh `u
    let hu ← fresh `hu
    match c.shape with
    | .noArgs => `(fun $u _ => ExactJSON.Value.Part.refl $u)
    | .single => `(fun $u $hu => ExactJSON.Derive.firstView_partBelow $(← chainPart h c.fields #[0] false) $u $hu)
    | .positional => `(fun $u $hu => ExactJSON.Derive.itemsView_partBelow
        (ExactJSON.Derive.PartsBelow.mono (Nat.le_of_lt $hu) $(← chainPart h c.fields (Array.range c.fields.size) false)))
    | .named => `(fun $u $hu => ExactJSON.Derive.keepWith_partBelow
        (ExactJSON.Derive.PartsBelow.mono (Nat.le_of_lt $hu) $(← chainPart h c.fields (keyOrder c.fields) true)))
  let avPart (h : Option Ident) : TermElabM Term := do
    let mut t ← `(ExactJSON.Derive.PartsBelow.nil)
    for c in sorted.reverse do
      t ← `(ExactJSON.Derive.PartsBelow.cons $(← payloadPart h c) $t)
    return t
  let casesBelow (h : Option Ident) : TermElabM Term := do
    let mut t ← `(ExactJSON.Derive.CasesBelow.nil)
    for c in sorted.reverse do
      t ← `(ExactJSON.Derive.CasesBelow.cons $(← chainPart' h c) $t)
    return t
  let sumPart (h : Option Ident) (v : Ident) : TermElabM Term := match style with
    | .external => do `(ExactJSON.Derive.keepWith_partBelow (v := $v) $(← avPart h))
    | .adjacent _ _ => do `(ExactJSON.Derive.keepAdjacent_partBelow (w := $v) $(← avPart h))
    | .internal _ => do `(ExactJSON.Derive.keepTagged_partBelow (w := $v) $(← casesBelow h))
    | .untagged => do `(ExactJSON.Derive.keepUnique_part $(← utestsT) $nodupT $v)
  let keepsT : TermElabM Term := match style with
    | .external => `(ExactJSON.Derive.keeps_keepWith _)
    | .adjacent _ _ => `(ExactJSON.Derive.keeps_keepAdjacent _ _ _)
    | .internal _ => `(ExactJSON.Derive.keeps_keepTagged _ _)
    | .untagged => do `(ExactJSON.Derive.keeps_keepUnique $(← utestsT) $nodupT)
  let names ← `([$tags,*])
  let hnProof ← keysSortedProof (sorted.map (·.tag))
  let sound ← match style with
    | .external => `(ExactJSON.Derive.decodeTagged_sound (alts := $altsList) (views := $viewsList) $altsView $x $w $h)
    | _ => do
      let law ← match style with
        | .adjacent t c => `(ExactJSON.Derive.adjRead_sound (tag := $(strLit t)) (content := $(strLit c))
            (tagFirst := $tfT) $(← htcT) $viewsList)
        | .internal _ => `(ExactJSON.Derive.intRead_sound $casesList)
        | _ => `(ExactJSON.Derive.untRead_sound $(← utestsT) $nodupT)
      `(ExactJSON.Derive.decodeWith_sound (read := $(← readT)) (wrap := $wrapT) (see := $(← seeT))
        (alts := $altsList) (views := $viewsList) $altsView $law $x $w $h)
  let body ← `(⟨fun $h => $sound, fun $hw => match $x:ident, $hw:ident with $bwdAlts:matchAlt*⟩)
  if !indVal.isRec then
    let iff ← `(have $hn : ExactJSON.keysIncrease $names = true := $hnProof
      $body)
    let rt ← `(have $hn : ExactJSON.keysIncrease $names = true := $hnProof
      match $x:ident with $rtAlts:matchAlt*)
    let pw ← fresh `w
    let partT ← `(fun $pw => have $hn : ExactJSON.keysIncrease $names = true := $hnProof
      $(← sumPart none pw))
    let maxT ← `(fun $x => have $hn : ExactJSON.keysIncrease $names = true := $hnProof
      (match $x:ident with $maxAlts:matchAlt* : ExactJSON.Derive.Covers (ExactJSON.toValue $x) $viewSelfT))
    return ← mkCmds iff rt partT maxT (← `(fun $x => match $x:ident with $vAlts:matchAlt*))
  let iff ← `(have $hn : ExactJSON.keysIncrease $names = true := $hnProof
    ExactJSON.Derive.fix_iff $auxStep $(← viewStepTerm style sorted ps.indType) $auxTo
      (fun $a => ExactJSON.NotNull.toValue_ne_null $a) (fun $a => match $a:ident with $boolAlts:matchAlt*)
      (fun $decode $view $ihv $ihk $x $w => $body) (fun _ => $(← keepsT)) $x $w)
  let rt ← `(have $hn : ExactJSON.keysIncrease $names = true := $hnProof
    ExactJSON.Derive.fix_ok $auxStep $auxTo (fun $decode $a $ih => match $a:ident with $rtAlts:matchAlt*) $x)
  let pself ← fresh `self
  let pv ← fresh `v
  let ph ← fresh `h
  let viewPart ← `(ExactJSON.Derive.fixView_part (step := $(← viewStepTerm style sorted ps.indType))
    (fun $pself $pv $ph => $(← sumPart (some ph) pv)))
  let maxT ← `(fun $x => have $hn : ExactJSON.keysIncrease $names = true := $hnProof
    ExactJSON.Derive.covers_of_depth $auxTo $viewSelfT (fun $a $ih => match $a:ident with $maxAlts:matchAlt*) $x)
  return ← mkCmds iff rt viewPart maxT
    (← `(ExactJSON.Derive.valid_of_depth $auxTo (fun $a $ih => match $a:ident with $vAlts:matchAlt*)))

/-- The classes that `derive_json` derives, in the order in which their instances use one another. -/
def jsonClasses : Array Name := #[``ToValue, ``FromValue, ``LawfulValue]

def mkJsonCmds (style : SumStyle) (declName cls : Name) : TermElabM (Array Command) :=
  if cls == ``ToValue then mkToValueCmds style declName
  else if cls == ``FromValue then mkFromValueCmds style declName
  else mkLawfulValueCmds style declName

def styleOf (kind : Ident) (keys : Array String) : CoreM SumStyle :=
  match kind.getId.eraseMacroScopes, keys with
  | `internal, #[tag] => return .internal tag
  | `adjacent, #[tag, content] => return .adjacent tag content
  | `untagged, #[] => return .untagged
  | _, _ => throwErrorAt kind
    "an ExactJSON style is `(internal \"tag\")`, `(adjacent \"tag\" \"content\")` or `(untagged)`"

def checkTarget (declName : Name) (styled : Bool) : CoreM Unit := do
  unless ← isInductive declName do
    if styled then throwError "an ExactJSON style is set on an inductive type, not on `{.ofConstName declName}`"
    throwError "ExactJSON instances are derived for an inductive type, not for `{.ofConstName declName}`"
  if styled && isStructure (← getEnv) declName then
    throwError "a structure is written as a table of its fields; a style applies to an inductive type with constructors"

/-- Whether the messages of the current command hold an error, also one of a proof that another thread elaborates. -/
def loggedError : CommandElabM Bool := do
  let s ← get
  return s.messages.hasErrors || s.snapshotTasks.any fun task => task.get.getAll.any (·.diagnostics.msgLog.hasErrors)

/-- Runs `act`, and drops every declaration that it adds when it throws or logs an error, so that a derivation that
fails leaves no declaration behind, and in particular none that depends on `sorry`. -/
def keepNoneOnError (act : CommandElabM Unit) : CommandElabM Unit := do
  let env ← getEnv
  let (messages, tasks) ← modifyGet fun s =>
    ((s.messages, s.snapshotTasks), { s with messages := {}, snapshotTasks := #[] })
  let finish (failed : Bool) : CommandElabM Unit := do
    if failed then setEnv env
    modify fun s => { s with messages := messages ++ s.messages, snapshotTasks := tasks ++ s.snapshotTasks }
  try act
  catch e =>
    finish true
    throw e
  finish (← loggedError)

/-- Elaborates the commands that derive the instance of `cls` for `declName`, in the scope in which a deriving clause
would. -/
def deriveFor (style? : Option SumStyle) (declName cls : Name) : CommandElabM Unit := do
  let env ← getEnv
  withScope (fun sc => { sc with
      opts := sc.opts.set `warn.exposeOnPrivate false
      isPublic := !isPrivateName declName
      isMeta := sc.isMeta || isMarkedMeta env declName }) do
    (← liftTermElabM (mkJsonCmds (style?.getD .external) declName cls)).forM elabCommand

@[command_elab deriveJson] def elabDeriveJson : CommandElab
  | `(derive_json $[($kind:ident $keys:str*)]? $[$classes:ident,* for]? $types:ident,*) => do
    let style? ← kind.mapM fun kind => liftCoreM (styleOf kind ((keys.getD #[]).map (·.getString)))
    let classes ← match classes with
      | none => pure jsonClasses
      | some named => do
        let named ← named.getElems.mapM fun c => do
          let cls ← liftCoreM (realizeGlobalConstNoOverloadWithInfo c)
          unless jsonClasses.contains cls do
            throwErrorAt c "derive_json derives `ExactJSON.ToValue`, `ExactJSON.FromValue` and \
              `ExactJSON.LawfulValue`, not `{.ofConstName cls}`"
          return cls
        pure (jsonClasses.filter named.contains)
    let types ← types.getElems.mapM fun t => return (t, ← liftCoreM (realizeGlobalConstNoOverloadWithInfo t))
    keepNoneOnError do
      for (ref, declName) in types do
        if ← loggedError then break
        withRef ref do
          liftCoreM (checkTarget declName style?.isSome)
          for cls in classes do
            if ← loggedError then break
            deriveFor style? declName cls
  | _ => throwUnsupportedSyntax

end ExactJSON.Derive

end
