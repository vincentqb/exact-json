module

public import ExactJSON.Codec
public import ExactJSON.Nest
public meta import Lean.Elab.Deriving.Basic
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

private theorem withContext_ok {α : Type u} {context : String} {x : Except String α} {a : α}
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

private theorem Agree.lookup {n : Nat} {k : String} {u : Value} (hu : u.depth < n) :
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

private theorem PartsBelow.lookup {n : Nat} {k : String} {f : Value → Value} :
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

def ctorsOf (indVal : InductiveVal) : MetaM (Array Ctor) := do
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
      return { name := ctorName, tag := ctorName.eraseMacroScopes.getString!, shape, fields,
               numParams := indVal.numParams }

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

def ctorPattern (indVal : InductiveVal) (ctor : Ctor) (vars : Array Ident) : TermElabM Term := do
  let holes ← (Array.range indVal.numParams).mapM fun _ => `(_)
  `(@$(mkIdent ctor.name):ident $holes:term* $vars:term*)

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

def encodeCtor (auxTo : Ident) (wf : Bool) (ctor : Ctor) (vars : Array Ident) : TermElabM Term := do
  `(ExactJSON.Derive.ofTag ($(strLit ctor.tag), $(← ctorPayload auxTo wf ctor vars)))

def varBinders (vars : Array Ident) : TermElabM (Array (TSyntax ``bracketedBinder)) :=
  vars.mapM fun v => `(bracketedBinderF| ($v : _))

def isWF (env : Environment) (indVal : InductiveVal) (fields : Array Fld) : Bool :=
  fields.any (·.nested) || (isStructure env indVal.name && fields.any (·.recursive))

def mkToValueCmds (declName : Name) : TermElabM (Array Command) := do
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
  let ctors ← ctorsOf indVal
  let wf := isWF env indVal (ctors.flatMap (·.fields))
  let mut alts := #[]
  let mut nnAlts := #[]
  let mut unfolds := #[]
  for ctor in ctors do
    let vars ← ctor.fields.mapM fun _ => fresh `a
    let pat ← ctorPattern indVal ctor vars
    alts := alts.push (← `(matchAltExpr| | $pat:term => $(← encodeCtor auxTo wf ctor vars)))
    if wf then
      let unfold := unfoldName declName ctor
      unfolds := unfolds.push (← `(theorem $unfold:ident $binders:bracketedBinder* $(← varBinders vars):bracketedBinder* :
          $auxTo $pat = $(← encodeCtor auxTo false ctor vars) := by
        rw [$auxTo:ident] <;> first | rfl | simp only [ExactJSON.Derive.arrEncW_eq, ExactJSON.Derive.listEncW_eq,
          ExactJSON.Derive.optEncW_eq, ExactJSON.Derive.optEntryW_eq, ExactJSON.Derive.prodEncW_eq]))
      nnAlts := nnAlts.push (← `(matchAltExpr| | $pat:term => by
        show $auxTo $pat ≠ ExactJSON.Value.null
        rw [$unfold:ident]
        exact ExactJSON.Derive.ofTag_ne_null _))
    else
      nnAlts := nnAlts.push (← `(matchAltExpr| | $pat:term =>
        ExactJSON.Derive.ofTag_ne_null ($(strLit ctor.tag), $(← ctorPayload auxTo false ctor vars))))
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
    let rd ← if useOpt && f.optional then `(ExactJSON.Derive.opt $(← read f useOpt) $(strLit (keyOf i)))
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
  `(@$(mkIdent ctor.name):ident $holes:term* $args:term*)

def ctorLambda (ctor : Ctor) (order : Array Nat) : TermElabM Term := do
  let ys ← ctor.fields.mapM fun _ => fresh `y
  let sortedYs := order.map (ys[·]!)
  `(fun $sortedYs:ident* => $(← ctorApp ctor (ys.map (⟨·.raw⟩))))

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
    let next : TermElabM Term := match f.nestAt useOpt, opt with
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

def viewStepTerm (ctors : Array Ctor) (result : Term) : TermElabM Term := do
  let self ← fresh `self
  let v ← fresh `v
  `(fun $self $v => ExactJSON.Value.keepWith $(← altViews ctors result self) $v)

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

def respectsTerm (ctors : Array Ctor) : TermElabM Term := do
  let self ← fresh `self
  let self' ← fresh `self'
  let v ← fresh `v
  let h ← fresh `h
  let u ← fresh `u
  let hu ← fresh `hu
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
  `(fun $self $self' $v $h => ExactJSON.Derive.keepWith_agree (v := $v) $t)

def recordRespects (fields : Array Fld) : TermElabM Term := do
  let self ← fresh `self
  let self' ← fresh `self'
  let v ← fresh `v
  let h ← fresh `h
  `(fun $self $self' $v $h => ExactJSON.Derive.keepWith_agree (v := $v) $(← agreeChain h fields (keyOrder fields) true))

def mkFromValueCmds (declName : Name) : TermElabM (Array Command) := do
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
  let ctors := sortByKey (← ctorsOf indVal) (·.tag)
  if !indVal.isRec then
    let alts ← ctors.mapM fun c => decodeAlt c plain
    return #[← `(def $auxFrom:ident $binders:bracketedBinder* ($v : ExactJSON.Value) : $resultType :=
        ExactJSON.Derive.decodeTagged [$alts,*] $v),
      ← inst (← `(fun $v => ExactJSON.Value.keepWith $(← altViews ctors ps.indType idView) $v))]
  let alts ← ctors.mapM fun c => decodeAlt c readRec
  return #[
    ← `(def $auxStep:ident $binders:bracketedBinder* ($decode : ExactJSON.Value → $resultType) ($v : ExactJSON.Value) :
      $resultType := ExactJSON.Derive.decodeTagged [$alts,*] $v),
    ← `(def $auxFrom:ident $binders:bracketedBinder* ($v : ExactJSON.Value) : $resultType :=
      ExactJSON.Derive.fix $auxStep $v),
    ← inst (← `(fun $v => ExactJSON.Derive.fixView $(← viewStepTerm ctors ps.indType) $v)),
    ← `(theorem $(auxName declName "view_eq"):ident $binders:bracketedBinder* ($v : ExactJSON.Value) :
      ExactJSON.FromValue.view (α := $(ps.indType)) $v =
        ExactJSON.Value.keepWith $(← altViews ctors ps.indType viewSelf) $v :=
      ExactJSON.Derive.fixView_eq (step := $(← viewStepTerm ctors ps.indType)) $(← respectsTerm ctors) $v)]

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
    let lemma ← if useOpt && f.optional then `(ExactJSON.Derive.opt_view) else `(ExactJSON.Derive.req_view)
    seen ← `(ExactJSON.Derive.seeAll_cons ($lemma $(hIds[k]!) $(← lawfulOf f useOpt)) $seen)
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
    let lemma ← if useOpt && f.optional then `(ExactJSON.Derive.opt_see) else `(ExactJSON.Derive.req_see)
    facts := facts.push (← `($lemma $hv $(← lawfulOf f useOpt)))
  tacs := tacs.push (← `(tactic| obtain $rflPat:ident := ExactJSON.Derive.seeAll_nil_inv $hs))
  let reads ← readsWith lam values facts
  tacs := tacs.push (← `(tactic| exact $(← wrap (← `(ExactJSON.Derive.decodeFields_of_fields (r := $r) $hf $reads)))))
  return tacs

def mkLawfulValueCmds (declName : Name) : TermElabM (Array Command) := do
  let indVal ← getConstInfoInduct declName
  checkType indVal
  let auxTo := auxName declName "toValue"
  let auxStep := auxName declName "step"
  let auxIff := auxName declName "fromValue_iff"
  let auxRT := auxName declName "fromValue_toValue"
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
    match f.nestAt useOpt with
    | some n => lawN ihv ihk n
    | none => pure lawfulField
  let fieldPart (h : Option Ident) (f : Fld) (useOpt : Bool) : TermElabM Term :=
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
  let mkCmds (iff rt viewPart valid : Term) : TermElabM (Array Command) := do
    return #[
      ← `(theorem $auxIff:ident $binders:bracketedBinder* ($x : $(ps.indType)) ($w : ExactJSON.Value) :
        ExactJSON.fromValue? $w = .ok $x ↔ ExactJSON.FromValue.view (α := $(ps.indType)) $w = ExactJSON.toValue $x :=
        $iff),
      ← `(theorem $auxRT:ident $binders:bracketedBinder* ($x : $(ps.indType)) :
        ExactJSON.fromValue? (ExactJSON.toValue $x) = .ok $x := $rt),
      ← `(instance $instName:ident $binders:bracketedBinder* : ExactJSON.LawfulValue $(ps.indType) where
        fromValue_iff := $auxIff
        view_toValue := fun $x => ($auxIff $x _).mp ($auxRT $x)
        view_part := $viewPart
        toValue_valid := $valid)]
  let idView ← `(id)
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
      return ← mkCmds iff rt viewPart validT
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
    return ← mkCmds iff rt viewPart validT
  let ctors ← ctorsOf indVal
  let wf := isWF env indVal (ctors.flatMap (·.fields))
  let sorted := sortByKey ctors (·.tag)
  let tags := sorted.map (strLit ·.tag)
  let hn ← fresh `hn
  let depthOf (ctor : Ctor) (i : Nat) : TermElabM Term := do
    match ctor.shape with
    | .noArgs | .single => `(ExactJSON.Derive.depth_ofTag_some)
    | .positional => `(ExactJSON.Derive.depth_ofTag_array $(← memTerm i))
    | .named =>
      let order := keyOrder ctor.fields
      `(ExactJSON.Derive.depth_ofTag_record $(← fitsTerm ctor.fields order) $(← memTerm (order.idxOf i)))
  let depthSomeOf (ctor : Ctor) (i : Nat) (hb : Term) : TermElabM Term := do
    let order := keyOrder ctor.fields
    `(ExactJSON.Derive.depth_ofTag_record $(← fitsTerm ctor.fields order)
      (ExactJSON.Derive.mem_of_map_some $hb $(← memTerm (order.idxOf i))))
  let readField : Fld → Bool → TermElabM Term := readerOf ⟨decode⟩
  let unfoldPre (c : Ctor) (hyps : Array Ident) (goal : Bool := true) : TermElabM (Array (TSyntax `tactic)) := do
    if !wf then return #[]
    let u := unfoldName declName c
    match hyps[0]?, goal with
    | none, _ => return #[← `(tactic| rw [$u:ident])]
    | some hyp, true => return #[← `(tactic| rw [$u:ident] at $hyp:ident ⊢)]
    | some hyp, false => return #[← `(tactic| rw [$u:ident] at $hyp:ident)]
  let roundTrip (ctor : Ctor) (vars : Array Ident) : TermElabM Term := do
    let j := (sorted.findIdx? (·.name == ctor.name)).getD 0
    let alts ← sorted.mapM fun c => decodeAlt c readField
    let head ← `(tactic| refine (ExactJSON.Derive.decodeTagged_ofTag (alts := [$alts,*]) (n := $(strLit ctor.tag))
      (p := $(← ctorPayload auxTo false ctor vars)) (alt := $(← decodeAltBody ctor readField))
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
        let b ← `($lam $(order.map (fun i => (⟨vars[i]!.raw⟩ : Term)))*)
        let r ← readerTerm ctor.fields lam readField true (ctor.fields[·]!.key) order
        let es ← order.mapM fun i => entryTerm auxTo false ctor.fields[i]! ⟨vars[i]!.raw⟩
        `(ExactJSON.Derive.withPayload_fields (name := $(strLit ctor.tag)) (schema := $(← schemaTerm ctor.fields))
          (es := [$es,*]) (r := $r) (b := $b) $(← keysSorted (sortedKeys ctor.fields))
          $(← fitsTerm ctor.fields order)
          $(← readsTerm lam order (fun i => entryFact ctor.fields[i]! true ⟨vars[i]!.raw⟩ (depthOf ctor i) (depthSomeOf ctor i))
            (fun i => ⟨vars[i]!.raw⟩)))
    let pre ← unfoldPre ctor #[ih]
    `(by $(← seqOf (pre ++ #[head, ← `(tactic| exact $payload)])))
  let validity (ctor : Ctor) (vars : Array Ident) : TermElabM Term := do
    let v (i : Nat) := rawValid ctor.fields[i]! ⟨vars[i]!.raw⟩ (depthOf ctor i)
    let t ← match ctor.shape with
      | .noArgs => `(ExactJSON.Derive.valid_ofTag_none)
      | .single => do `(ExactJSON.Derive.valid_ofTag_some $(← v 0))
      | .positional => do
        let mut t ← `(ExactJSON.Derive.itemsValid_nil)
        for i in (Array.range ctor.fields.size).reverse do
          t ← `(ExactJSON.Derive.itemsValid_cons $(← v i) $t)
        `(ExactJSON.Derive.valid_ofTag_some (ExactJSON.Derive.valid_array $t))
      | .named => do
        let order := keyOrder ctor.fields
        `(ExactJSON.Derive.valid_ofTag_some (ExactJSON.Derive.valid_record (schema := $(← schemaTerm ctor.fields))
          $(← keysSorted (sortedKeys ctor.fields))
          $(← allValidTerm order fun i t => entryValid ctor.fields[i]! true ⟨vars[i]!.raw⟩ (depthOf ctor i)
            (depthSomeOf ctor i) t)))
    if wf then `(by $(← seqOf ((← unfoldPre ctor #[ih]) ++ #[← `(tactic| exact $t)]))) else pure t
  let selfView : Term := if indVal.isRec then ⟨view⟩ else idView
  let altsList ← `([$(← sorted.mapM fun c => decodeAlt c readField),*])
  let viewsList ← altViews sorted ps.indType selfView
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
        pure (#[← `(tactic| obtain ⟨$y:ident, $rflPat:ident, $hy:ident⟩ :=
          ExactJSON.Derive.single_sound (k := $tag) $ha $(← lawfulOf c.fields[0]! false))] ++ pre ++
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
          (fun q => ExactJSON.Derive.ofTag ($tag, some (ExactJSON.Value.array ⟨q⟩))) $items))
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
          (fun body => `(congrArg (fun q => ExactJSON.Derive.ofTag ($tag, some q)) $body)) pre
        pure (#[← `(tactic| obtain ⟨$v:ident, $rflPat:ident, $h1:ident⟩ := ExactJSON.Derive.withPayload_ok $ha)] ++ rest)
    `(fun $p $a $ha => by $(← seqOf tacs))
  let mut altsView ← `(ExactJSON.Derive.AltsView.nil)
  for c in sorted.reverse do
    altsView ← `(ExactJSON.Derive.AltsView.cons (k := $(strLit c.tag)) (alt := $(← decodeAltBody c readField))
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
        let es ← order.mapM fun i => entryTerm auxTo false c.fields[i]! ⟨vars[i]!.raw⟩
        let v ← fresh `v
        let hv ← fresh `hv
        let rest ← recordBackward c.fields order true lawfulOf (strLit c.tag) schema cviews
          (← keysSorted (sortedKeys c.fields)) (← fitsTerm c.fields order) (← `([$es,*])) hv lam r
          (order.map fun i => (⟨vars[i]!.raw⟩ : Term)) fun t => `(ExactJSON.Derive.withPayload_of $t)
        `(fun $p $hp => by $(← seqOf (#[← `(tactic| obtain ⟨$v:ident, $rflPat:ident, $hv:ident⟩ :=
          ExactJSON.Derive.some_of_map $hp)] ++ rest)))
    let core ← `(ExactJSON.Derive.decodeTagged_of_view (alts := $altsList) (views := $viewsList) (k := $(strLit c.tag))
      (alt := $(← decodeAltBody c readField)) (f := $(← payloadView c ps.indType selfView))
      (q := $(← ctorPayload auxTo false c vars)) (ExactJSON.nodup_of_increase $hn) rfl $(← memTerm j) $(← memTerm j) $hw
      $perAlt)
    if wf then `(by $(← seqOf ((← unfoldPre c #[hw] false) ++ #[← `(tactic| exact $core)]))) else pure core
  let mut rtAlts := #[]
  let mut vAlts := #[]
  let mut bwdAlts := #[]
  let mut boolAlts := #[]
  for ctor in ctors do
    let vars ← ctor.fields.mapM fun _ => fresh `a
    let pat ← ctorPattern indVal ctor vars
    rtAlts := rtAlts.push (← `(matchAltExpr| | $pat:term => $(← roundTrip ctor vars)))
    vAlts := vAlts.push (← `(matchAltExpr| | $pat:term => $(← validity ctor vars)))
    bwdAlts := bwdAlts.push (← `(matchAltExpr| | $pat:term, $hw:ident => $(← ctorBackward ctor vars)))
    let boolProof ← if wf then
        `(by $(← seqOf ((← unfoldPre ctor #[]) ++ #[← `(tactic| exact ExactJSON.Derive.ofTag_ne_boolean _)])))
      else `(ExactJSON.Derive.ofTag_ne_boolean _)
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
  let names ← `([$tags,*])
  let hnProof ← keysSortedProof (sorted.map (·.tag))
  let body ← `(⟨fun $h => ExactJSON.Derive.decodeTagged_sound (alts := $altsList) (views := $viewsList) $altsView $x $w $h,
    fun $hw => match $x:ident, $hw:ident with $bwdAlts:matchAlt*⟩)
  if !indVal.isRec then
    let iff ← `(have $hn : ExactJSON.keysIncrease $names = true := $hnProof
      $body)
    let rt ← `(have $hn : ExactJSON.keysIncrease $names = true := $hnProof
      match $x:ident with $rtAlts:matchAlt*)
    return ← mkCmds iff rt (← `(fun $w => ExactJSON.Derive.keepWith_partBelow $(← avPart none)))
      (← `(fun $x => match $x:ident with $vAlts:matchAlt*))
  let iff ← `(have $hn : ExactJSON.keysIncrease $names = true := $hnProof
    ExactJSON.Derive.fix_iff $auxStep $(← viewStepTerm sorted ps.indType) $auxTo
      (fun $a => ExactJSON.NotNull.toValue_ne_null $a) (fun $a => match $a:ident with $boolAlts:matchAlt*)
      (fun $decode $view $ihv $ihk $x $w => $body) (fun _ => ExactJSON.Derive.keeps_keepWith _) $x $w)
  let rt ← `(have $hn : ExactJSON.keysIncrease $names = true := $hnProof
    ExactJSON.Derive.fix_ok $auxStep $auxTo (fun $decode $a $ih => match $a:ident with $rtAlts:matchAlt*) $x)
  let pself ← fresh `self
  let pv ← fresh `v
  let ph ← fresh `h
  let viewPart ← `(ExactJSON.Derive.fixView_part (step := $(← viewStepTerm sorted ps.indType))
    (fun $pself $pv $ph => ExactJSON.Derive.keepWith_partBelow (v := $pv) $(← avPart (some ph))))
  return ← mkCmds iff rt viewPart
    (← `(ExactJSON.Derive.valid_of_depth $auxTo (fun $a $ih => match $a:ident with $vAlts:matchAlt*)))

def runHandler (mk : Name → TermElabM (Array Command)) (declNames : Array Name) : CommandElabM Bool := do
  if declNames.isEmpty || !(← declNames.allM isInductive) then return false
  for declName in declNames do
    let cmds ← liftTermElabM (mk declName)
    cmds.forM elabCommand
  return true

initialize
  registerDerivingHandler ``ToValue (runHandler mkToValueCmds)
  registerDerivingHandler ``FromValue (runHandler mkFromValueCmds)
  registerDerivingHandler ``LawfulValue (runHandler mkLawfulValueCmds)

end ExactJSON.Derive

end
