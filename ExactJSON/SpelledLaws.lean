module

public import ExactJSON.Spelled
public import ExactJSON.GrammarLaws

public section

namespace ExactJSON

namespace Spelled

mutual

private theorem val_any : ∀ {cs : List Char} {v : Value}, Val .any cs v → Rfc8259.Val cs v
  | _, _, .null => .null
  | _, _, .true => .true
  | _, _, .false => .false
  | _, _, .number h => .number h
  | _, _, .string h => .string h
  | _, _, .emptyArray h => .emptyArray h
  | _, _, .array ha he hb => .array ha (elements_any he) hb
  | _, _, .emptyTable h => .emptyTable h
  | _, _, .table ha hm hb ho => .table ha (members_any hm) hb ho.1 ho.2

private theorem elements_any : ∀ {cs : List Char} {vs : List Value}, Elements .any cs vs → Rfc8259.Elements cs vs
  | _, _, .last h => .last (val_any h)
  | _, _, .cons hv ha hb hr => .cons (val_any hv) ha hb (elements_any hr)

private theorem members_any : ∀ {cs : List Char} {ms : List (String × Value)}, Members .any cs ms →
    Rfc8259.Members cs ms
  | _, _, .last hk ha hb hv => .last hk ha hb (val_any hv)
  | _, _, .cons hk ha hb hv hc hd hr => .cons hk ha hb (val_any hv) hc hd (members_any hr)

end

mutual

private theorem any_val : ∀ {cs : List Char} {v : Value}, Rfc8259.Val cs v → Val .any cs v
  | _, _, .null => .null
  | _, _, .true => .true
  | _, _, .false => .false
  | _, _, .number h => .number h
  | _, _, .string h => .string h
  | _, _, .emptyArray h => .emptyArray h
  | _, _, .array ha he hb => .array ha (any_elements he) hb
  | _, _, .emptyTable h => .emptyTable h
  | _, _, .table ha hm hb hp hs => .table ha (any_members hm) hb ⟨hp, hs⟩

private theorem any_elements : ∀ {cs : List Char} {vs : List Value}, Rfc8259.Elements cs vs → Elements .any cs vs
  | _, _, .last h => .last (any_val h)
  | _, _, .cons hv ha hb hr => .cons (any_val hv) ha hb (any_elements hr)

private theorem any_members : ∀ {cs : List Char} {ms : List (String × Value)}, Rfc8259.Members cs ms →
    Members .any cs ms
  | _, _, .last hk ha hb hv => .last hk ha hb (any_val hv)
  | _, _, .cons hk ha hb hv hc hd hr => .cons hk ha hb (any_val hv) hc hd (any_members hr)

end

theorem text_any {cs : List Char} {v : Value} : Text .any cs v ↔ Rfc8259.Text cs v := by
  rw [Rfc8259.text_iff_strict]
  constructor
  · rintro ⟨a, b, c, rfl, ha, hb, hc⟩
    exact ⟨a, b, c, rfl, ha, val_any hb, hc⟩
  · rintro ⟨a, b, c, rfl, ha, hb, hc⟩
    exact ⟨a, b, c, rfl, ha, any_val hb, hc⟩

private theorem increase_iff (k : String) (l : List String) :
    keysIncreaseFrom k l = true ↔ (k :: l).Pairwise (· < ·) := by
  induction l generalizing k with
  | nil => simp [keysIncreaseFrom]
  | cons x rest ih =>
    simp only [keysIncreaseFrom, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hx, hp⟩
      refine List.Pairwise.cons ?_ hp
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact Std.lt_trans hx (List.rel_of_pairwise_cons hp hy)
    · intro h
      exact ⟨List.rel_of_pairwise_cons h (List.mem_cons_self ..), h.of_cons⟩

private theorem keysIncrease_iff (l : List String) : keysIncrease l = true ↔ l.Pairwise (· < ·) := by
  cases l with
  | nil => simp [keysIncrease]
  | cons k rest => exact increase_iff k rest

private theorem elements_ne_nil {sp : Spelling} {cs : List Char} {vs : List Value} (h : Elements sp cs vs) :
    vs ≠ [] := by
  cases h <;> simp

private theorem members_ne_nil {sp : Spelling} {cs : List Char} {ms : List (String × Value)} (h : Members sp cs ms) :
    ms ≠ [] := by
  cases h <;> simp

private theorem write_array (items : List Value) :
    (write (.array ⟨items⟩)).toList = '[' :: [] ++ (writeItems items).toList ++ [] ++ [']'] := by
  simp [write, String.toList_append]

private theorem write_table (ms : List (String × Value)) :
    (write (.table ⟨ms⟩)).toList = '{' :: [] ++ (writeMembers ms).toList ++ [] ++ ['}'] := by
  simp [write, String.toList_append]

mutual

private theorem val_canonical : ∀ {cs : List Char} {v : Value}, Val .canonical cs v →
    v.Valid ∧ cs = (write v).toList
  | _, _, .null => ⟨rfl, rfl⟩
  | _, _, .true => ⟨rfl, rfl⟩
  | _, _, .false => ⟨rfl, rfl⟩
  | _, _, .number ⟨hv, hw⟩ => by
    refine ⟨?_, hw⟩
    rcases hv with ⟨n, rfl⟩ | ⟨d, rfl⟩ <;> rfl
  | _, _, .string h => ⟨rfl, h⟩
  | _, _, .emptyArray (w := w) h => by
    have hw : w = [] := h
    subst hw
    exact ⟨rfl, rfl⟩
  | _, _, .array (a := a) (b := b) (vs := vs) ha he hb => by
    have ha' : a = [] := ha
    have hb' : b = [] := hb
    subst ha' hb'
    obtain ⟨hv, rfl⟩ := elements_canonical he
    exact ⟨hv, (write_array vs).symm⟩
  | _, _, .emptyTable (w := w) h => by
    have hw : w = [] := h
    subst hw
    exact ⟨rfl, rfl⟩
  | _, _, .table (a := a) (b := b) (sorted := sorted) ha hm hb ho => by
    have ha' : a = [] := ha
    have hb' : b = [] := hb
    subst ha' hb'
    obtain ⟨rfl, hs⟩ := ho
    obtain ⟨hv, rfl⟩ := members_canonical hm
    refine ⟨?_, (write_table _).symm⟩
    show (keysIncrease (sorted.map (·.1)) && membersValid sorted) = true
    rw [Bool.and_eq_true, keysIncrease_iff]
    exact ⟨hs, hv⟩

private theorem elements_canonical : ∀ {cs : List Char} {vs : List Value}, Elements .canonical cs vs →
    itemsValid vs = true ∧ cs = (writeItems vs).toList
  | _, _, .last h => by
    obtain ⟨hv, rfl⟩ := val_canonical h
    exact ⟨by simp [itemsValid, hv], rfl⟩
  | _, _, .cons (a := a) (b := b) (vs := vs) hv ha hb hr => by
    have ha' : a = [] := ha
    have hb' : b = [] := hb
    subst ha' hb'
    obtain ⟨hx, rfl⟩ := val_canonical hv
    obtain ⟨hxs, rfl⟩ := elements_canonical hr
    cases vs with
    | nil => exact absurd rfl (elements_ne_nil hr)
    | cons y ys =>
      simp only [itemsValid, Bool.and_eq_true] at hxs
      exact ⟨by simp [itemsValid, hx, hxs], by simp [writeItems, String.toList_append]⟩

private theorem members_canonical : ∀ {cs : List Char} {ms : List (String × Value)}, Members .canonical cs ms →
    membersValid ms = true ∧ cs = (writeMembers ms).toList
  | _, _, .last (a := a) (b := b) hk ha hb hv => by
    have ha' : a = [] := ha
    have hb' : b = [] := hb
    subst ha' hb'
    have hk' := hk
    simp only [Str] at hk'
    subst hk'
    obtain ⟨hx, rfl⟩ := val_canonical hv
    exact ⟨by simp [membersValid, hx], by simp [writeMembers, String.toList_append]⟩
  | _, _, .cons (a := a) (b := b) (c := c) (d := d) (ms := ms) hk ha hb hv hc hd hr => by
    have ha' : a = [] := ha
    have hb' : b = [] := hb
    have hc' : c = [] := hc
    have hd' : d = [] := hd
    subst ha' hb' hc' hd'
    have hk' := hk
    simp only [Str] at hk'
    subst hk'
    obtain ⟨hx, rfl⟩ := val_canonical hv
    obtain ⟨hxs, rfl⟩ := members_canonical hr
    cases ms with
    | nil => exact absurd rfl (members_ne_nil hr)
    | cons m ms =>
      obtain ⟨k', x'⟩ := m
      simp only [membersValid, Bool.and_eq_true] at hxs
      exact ⟨by simp [membersValid, hx, hxs], by simp [writeMembers, String.toList_append]⟩

end

mutual

private theorem canonical_val : ∀ (v : Value), v.Valid → Val .canonical (write v).toList v
  | .null, _ => .null
  | .boolean true, _ => .true
  | .boolean false, _ => .false
  | .integer n, _ => .number ⟨.inl ⟨n, rfl⟩, rfl⟩
  | .decimal d, _ => .number ⟨.inr ⟨d, rfl⟩, rfl⟩
  | .string s, _ => .string rfl
  | .array ⟨[]⟩, _ => by
    rw [write_array]
    exact .emptyArray rfl
  | .array ⟨x :: xs⟩, hv => by
    rw [write_array]
    exact .array rfl (canonical_elements (x :: xs) (by simp) hv) rfl
  | .table ⟨[]⟩, _ => by
    rw [write_table]
    exact .emptyTable rfl
  | .table ⟨m :: ms⟩, hv => by
    have hv' : (keysIncrease ((m :: ms).map (·.1)) && membersValid (m :: ms)) = true := hv
    rw [Bool.and_eq_true, keysIncrease_iff] at hv'
    rw [write_table]
    exact .table rfl (canonical_members (m :: ms) (by simp) hv'.2) rfl ⟨rfl, hv'.1⟩

private theorem canonical_elements : ∀ (vs : List Value), vs ≠ [] → itemsValid vs = true →
    Elements .canonical (writeItems vs).toList vs
  | [], h, _ => absurd rfl h
  | [x], _, hv => by
    simp only [itemsValid, Bool.and_true] at hv
    exact .last (canonical_val x hv)
  | x :: y :: ys, _, hv => by
    simp only [itemsValid, Bool.and_eq_true] at hv
    have e : (writeItems (x :: y :: ys)).toList =
        (write x).toList ++ [] ++ ',' :: [] ++ (writeItems (y :: ys)).toList := by
      simp [writeItems, String.toList_append]
    rw [e]
    exact .cons (canonical_val x hv.1) rfl rfl (canonical_elements (y :: ys) (by simp) (by simp [itemsValid, hv.2]))

private theorem canonical_members : ∀ (ms : List (String × Value)), ms ≠ [] → membersValid ms = true →
    Members .canonical (writeMembers ms).toList ms
  | [], h, _ => absurd rfl h
  | [(k, x)], _, hv => by
    simp only [membersValid, Bool.and_true] at hv
    have e : (writeMembers [(k, x)]).toList = (stringText k).toList ++ [] ++ ':' :: [] ++ (write x).toList := by
      simp [writeMembers, String.toList_append]
    rw [e]
    exact .last rfl rfl rfl (canonical_val x hv)
  | (k, x) :: m :: ms, _, hv => by
    simp only [membersValid, Bool.and_eq_true] at hv
    have e : (writeMembers ((k, x) :: m :: ms)).toList = (stringText k).toList ++ [] ++ ':' :: [] ++
        (write x).toList ++ [] ++ ',' :: [] ++ (writeMembers (m :: ms)).toList := by
      simp [writeMembers, String.toList_append]
    rw [e]
    exact .cons rfl rfl rfl (canonical_val x hv.1) rfl rfl
      (canonical_members (m :: ms) (by simp) (by obtain ⟨k', x'⟩ := m; simpa [membersValid] using hv.2))

end

theorem text_canonical {cs : List Char} {v : Value} : Text .canonical cs v ↔ v.Valid ∧ cs = (write v).toList := by
  constructor
  · rintro ⟨a, b, c, rfl, ha, hb, hc⟩
    have ha' : a = [] := ha
    have hc' : c = [] := hc
    subst ha' hc'
    simpa using val_canonical hb
  · rintro ⟨hv, rfl⟩
    exact ⟨[], _, [], by simp, rfl, canonical_val v hv, rfl⟩

end Spelled

end ExactJSON
