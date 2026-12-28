import BtcLean.Impl.ISA.Tape.Done
import BtcLean.Impl.ISA.Tape.Fill
import BtcLean.Impl.ISA.Tape.Reach

/-!
  # Symbolic calls

  A call reads the arguments from the memory of the run and writes down one operation for each
  result word.

  Checked claims:
  * The called function has the memory ranges that it needs.
  * After the call the new slots describe the memory.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Reflect (Shape Place Layout Result nth forceNat forceNat_eq)

/-- The operands with the words at a place. -/
def grab (o : Object) (t : Log) (slots : Slots) (q : Place) : Nat → Result (Log × List Operand)
  | 0 => .ok (t, [])
  | n + 1 => (grab o t slots q n).bind fun (t, xs) =>
    Log.next (slots.load t ⟨q.range, q.offset + 8 * n⟩ (o.width n)) fun t c => match c.operand with
      | some x => .ok (t, List.append xs [x])
      | none => .fail 34

/-- The operands with the words of the objects that a function reads. -/
def grabAll (t : Log) (slots : Slots) : List Object → List Place → Result (Log × List Operand)
  | o :: os, q :: qs => match o.read with
    | true => (grab o t slots q o.count).bind fun (t, xs) =>
      (grabAll t slots os qs).bind fun (t, ys) => .ok (t, List.append xs ys)
    | false => grabAll t slots os qs
  | _, _ => .ok (t, [])

/-- The operands with some words in registers. -/
def grabScalars (reg : Nat → Content) : List Nat → Result (List Operand)
  | [] => .ok []
  | i :: rest => match (reg i).operand with
    | some x => (grabScalars reg rest).bind fun xs => .ok (x :: xs)
    | none => .fail 35

/-- Evaluate a list of operands. -/
def forceOperands {α : Type} : List Operand → (List Operand → α) → α
  | [], k => k []
  | .node i :: rest, k => forceNat i fun i => forceOperands rest fun rest => k (.node i :: rest)
  | .const c :: rest, k => forceNat c fun c => forceOperands rest fun rest => k (.const c :: rest)

/-- The last words are short. The offsets are full words, or an object of four bytes is in the
second half of a word. -/
def neat : List Object → List Place → Bool
  | o :: os, q :: qs => Nat.ble o.tail 8 &&
      ((q.offset % 8).beq 0 ||
        (o.words.beq 0 && o.tail.beq 4 && !o.full && (q.offset % 8).beq 4)) &&
      neat os qs
  | _, _ => true

/-- Write down the results of a function. -/
def emit (t : Log) (f : Nat) (args : List Operand) : Nat → Log
  | 0 => t
  | n + 1 => (emit t f args n).write (.call f args n)

/-- The slot of result word `k` of an object at a place. The word has the number `i`. -/
def resultSlot (o : Object) (q : Place) (k i : Nat) : Slot := match (q.offset % 8).beq 4 with
  | true => ⟨4, [.top, .word i]⟩
  | false => ⟨o.width k, [.word i]⟩

/-- The slots of the results. The first result has the number `size`. -/
def results (size : Nat) : List Object → List Place → List (Place × Slot)
  | o :: os, q :: qs => match o.written with
    | true => (List.range o.count).map (fun k =>
        (⟨q.range, q.offset + 8 * k⟩, resultSlot o q k (size + k))) ++
          results (size + o.count) os qs
    | false => results size os qs
  | _, _ => []

namespace Callee

/-- The number of result words in memory. -/
def width (c : Callee) : Nat :=
  c.objects.foldr (fun o n => match o.written with | true => o.count + n | false => n) 0

/-- The slots after a call. Nothing is known about the stack area of the called function. -/
def after (c : Callee) (slots : Slots) (size : Nat) (q : Place) (qs : List Place) : Slots :=
  (slots.forget q.range (q.offset / 8) c.frame).setAll (results size c.objects qs)

/-- The effect of a call. The last component describes the result in a register. -/
def call (c : Callee) (shapes : List Shape) (t : Log) (reg : Nat → Content) (slots : Slots) :
    Result (Log × Slots × Content) :=
  (c.reach shapes reg).bind fun (q, qs) => match separate c.shapes (q :: qs) with
    | false => .fail 36
    | true => match neat c.objects qs && (c.same.all fun e => (reg e.1).beq (reg e.2)) &&
        (c.fixed.all fun e => (reg e.1).beq (Content.const e.2)) with
      | false => .fail 37
      | true => (grabAll t slots c.objects qs).bind fun (t, xs) =>
      (grabScalars reg c.scalars).bind fun ys => forceOperands (List.append xs ys) fun args =>
        forceNat t.size fun size => match c.result with
          | some _ => .ok (emit t c.number args (c.width + 1),
              c.after slots size q qs, .word (size + c.width))
          | none => .ok (emit t c.number args c.width, c.after slots size q qs, .top)

end Callee

variable {W : World} {t t' : Log} {p : Permissions} {shapes : List Shape} {m m' : Memory}
  {slots slots' : Slots} {q : Place} {qs : List Place} {n : Nat} {xs ys : List Operand}
  {vs ws : List Word} {reg : Nat → Content} {r r' : Nat → Word} {c : Callee} {s : Shape}
  {back : Word} {res : Content}

theorem forceOperands_eq {α : Type} (l : List Operand) (k : List Operand → α) :
    forceOperands l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x rest ih => cases x <;> rw [forceOperands, forceNat_eq, ih]

/-- The values of operands do not change. -/
theorem values_later (more : t.Extends W.calls W.inputs t')
    (h : Operand.values (t.words W.calls W.inputs) xs = some vs) :
    Operand.values (t'.words W.calls W.inputs) xs = some vs := by
  induction xs generalizing vs with
  | nil => exact h
  | cons x xs ih =>
    unfold Operand.values at h ⊢
    split at h
    · rename_i v vs' one rest
      have : x.value (t'.words W.calls W.inputs) = some v := by
        cases x with
        | node i => exact more _ _ one
        | const c => exact one
      rw [this, ih rest]
      exact h
    · contradiction

theorem values_append {words : List Word} (one : Operand.values words xs = some vs)
    (two : Operand.values words ys = some ws) :
    Operand.values words (xs ++ ys) = some (vs ++ ws) := by
  induction xs generalizing vs with
  | nil =>
    cases one
    exact two
  | cons x xs ih =>
    unfold Operand.values at one
    split at one
    · rename_i v vs' first rest
      cases one
      rw [List.cons_append, Operand.values, first, ih rest]
      rfl
    · contradiction

theorem grab_grows {o : Object} (h : grab o t slots q n = .ok (t', xs)) : t.Grows t' := by
  induction n generalizing t' xs with
  | zero =>
    cases h
    exact .refl
  | succ n ih =>
    obtain ⟨⟨t1, xs1⟩, one, h⟩ := Result.of_bind h
    unfold Log.next at h
    dsimp only at h
    split at h
    · cases h
      exact (ih one).trans Slots.load_grows
    · contradiction

theorem grabAll_grows {os : List Object} (h : grabAll t slots os qs = .ok (t', xs)) :
    t.Grows t' := by
  induction os generalizing t xs qs with
  | nil =>
    cases h
    exact .refl
  | cons o os ih =>
    cases qs with
    | nil =>
      cases h
      exact .refl
    | cons q qs =>
      unfold grabAll at h
      split at h
      · obtain ⟨⟨t1, xs1⟩, one, h⟩ := Result.of_bind h
        obtain ⟨⟨t2, xs2⟩, two, h⟩ := Result.of_bind h
        cases h
        exact (grab_grows one).trans (ih two)
      · exact ih h

theorem emit_grows {f : Nat} : t.Grows (emit t f xs n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.trans Log.write_grows

theorem neat_get {os : List Object} {k : Nat} {o : Object} (h : neat os qs = true)
    (one : os[k]? = some o) (two : qs[k]? = some q) :
    o.tail ≤ 8 ∧
      (q.offset % 8 = 0 ∨ o.words = 0 ∧ o.tail = 4 ∧ o.full = false ∧ q.offset % 8 = 4) := by
  induction os generalizing qs k with
  | nil => contradiction
  | cons o' os ih =>
    cases qs with
    | nil => contradiction
    | cons q' qs =>
      rw [neat, Bool.and_eq_true, Bool.and_eq_true] at h
      cases k with
      | zero =>
        cases one
        cases two
        refine ⟨Nat.ble_eq.mp h.1.1, ?_⟩
        rcases Bool.or_eq_true_iff.mp h.1.2 with whole | half
        · exact .inl (Nat.eq_of_beq_eq_true whole)
        · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at half
          exact .inr ⟨Nat.eq_of_beq_eq_true half.1.1.1, Nat.eq_of_beq_eq_true half.1.1.2,
            half.1.2, Nat.eq_of_beq_eq_true half.2⟩
      | succ k => exact ih h.2 one two

theorem neat_rest {os : List Object} {o : Object} (h : neat (o :: os) (q :: qs) = true) :
    neat os qs = true := by
  rw [neat, Bool.and_eq_true] at h
  exact h.2

/-- The operands have the words at the address. -/
theorem grab_holds {need : Shape} {a : Word} (sound : t.Sound W.inputs)
    (held : slots.Holds W t shapes m)
    {o : Object} (part : Reached W.place shapes need a q s) (le : n ≤ o.count)
    (size : need.size = o.size)
    (aligned : q.offset % 8 = 0 ∨ o.words = 0 ∧ o.tail = 4 ∧ o.full = false ∧ q.offset % 8 = 4)
    (short : o.tail ≤ 8) (h : grab o t slots q n = .ok (t', xs)) :
    Operand.values (t'.words W.calls W.inputs) xs = some (o.firstWords m a n) := by
  induction n generalizing t' xs with
  | zero =>
    cases h
    rfl
  | succ n ih =>
    obtain ⟨⟨t1, xs1⟩, one, h⟩ := Result.of_bind h
    have grown := grab_grows one
    have bound := part.bound
    rw [size] at bound
    have inside := Object.bound (o := o) (k := n) le
    have pos := Object.width_pos (o := o) (k := n) le
    have small := Object.width_le (k := n) short
    have within : (q.offset + 8 * n) % 8 + o.width n ≤ 8 := by
      rcases aligned with whole | ⟨none, four, -, half⟩
      · omega
      · have one : o.count = 1 := by rw [Object.count, four, none]
        obtain rfl : n = 0 := by omega
        have : o.width 0 = 4 := by rw [Object.width, none]; exact four
        omega
    have loaded := Slots.load_gives (q := ⟨q.range, q.offset + 8 * n⟩) (width := o.width n) (s := s)
      (base := s.base) (off := s.offset + (q.offset + 8 * n)) (write := false)
      (grown.sound sound) (held.later grown.extends) (by omega)
      ⟨part.range, rfl, rfl, by dsimp only; omega, nofun⟩ within
    unfold Log.next at h
    dsimp only at h loaded
    split at h
    · rename_i x eq
      cases h
      have last := Content.operand_value eq loaded.holds
      rw [Object.firstWords, List.range_succ, List.map_append]
      refine values_append (values_later loaded.more (ih (by omega) one)) ?_
      rw [Operand.values, last, Operand.values]
      dsimp only [List.map]
      rw [part.start, BitVec.add_assoc, ← BitVec.ofNat_add]
    · contradiction

/-- The words of the objects. -/
theorem grabAll_holds {os : List Object} (sound : t.Sound W.inputs)
    (held : slots.Holds W t shapes m)
    (parts : Parts W shapes (c.place back r) (os.map Callee.shape) qs)
    (clean : neat os qs = true)
    (h : grabAll t slots os qs = .ok (t', xs)) :
    Operand.values (t'.words W.calls W.inputs) xs = some (gathered (·.read) r m os) := by
  induction os generalizing t xs qs with
  | nil =>
    cases h
    rfl
  | cons o os ih =>
    cases parts with
    | cons one rest =>
      obtain ⟨s, one⟩ := one
      rw [gathered, List.flatMap_cons]
      unfold grabAll at h
      split at h
      · rename_i own
        rw [own]
        obtain ⟨⟨t1, xs1⟩, first, h⟩ := Result.of_bind h
        obtain ⟨⟨t2, xs2⟩, second, h⟩ := Result.of_bind h
        cases h
        have grown := grab_grows first
        refine values_append (values_later (grabAll_grows second).extends ?_)
          (ih (grown.sound sound) (held.later grown.extends) rest
            (neat_rest clean) second)
        have := grab_holds sound held one (Nat.le_refl _) rfl
          (neat_get (k := 0) clean rfl rfl).2 (neat_get (k := 0) clean rfl rfl).1 first
        exact this
      · rename_i own
        rw [own]
        exact ih sound held rest (neat_rest clean) h

private theorem grabScalars_holds (held : ∀ i, (reg i).Holds W t (r i)) {l : List Nat}
    (h : grabScalars reg l = .ok xs) :
    Operand.values (t.words W.calls W.inputs) xs = some (l.map r) := by
  induction l generalizing xs with
  | nil =>
    cases h
    rfl
  | cons i l ih =>
    unfold grabScalars at h
    split at h
    · rename_i x eq
      obtain ⟨ys, rest, h⟩ := Result.of_bind h
      cases h
      rw [Operand.values, Content.operand_value eq (held i), ih rest]
      rfl
    · contradiction

/-- The words of the results. -/
theorem emit_holds {f j : Nat} (sound : t.Sound W.inputs)
    (h : Operand.values (t.words W.calls W.inputs) xs = some vs) (lt : j < n) :
    pick ((emit t f xs n).words W.calls W.inputs) (t.size + j) = some (W.calls f vs j) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact Log.write_extends _ _ (ih lt)
    · have grown : t.Grows (emit t f xs j) := emit_grows
      have size : (emit t f xs j).size = t.size + j := by
        clear ih lt grown
        induction j with
        | zero => rfl
        | succ j ih => exact congrArg (· + 1) ih
      rw [← size]
      refine Log.write_last (grown.sound sound) ?_
      rw [Operation.value, values_later grown.extends h]

private theorem written_length (os : List Object) : (gathered (·.written) r m os).length =
    os.foldr (fun o n => match o.written with | true => o.count + n | false => n) 0 := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [gathered, List.flatMap_cons, List.length_append, List.foldr_cons, ← ih, gathered]
    cases o.written
    · rw [List.length_nil, Nat.zero_add]
    · rw [Object.wordsAt_length]

private theorem results_touch {os : List Object} {size k l : Nat} {o : Object}
    (one : os[k]? = some o) (two : qs[k]? = some q) (own : o.written = true) (lt : l < o.count) :
    ∃ e ∈ results size os qs, e.1 = ⟨q.range, q.offset + 8 * l⟩ := by
  induction os generalizing qs size k with
  | nil => contradiction
  | cons o' os ih =>
    cases qs with
    | nil => contradiction
    | cons q' qs =>
      unfold results
      cases k with
      | zero =>
        cases one
        cases two
        rw [own]
        exact ⟨_, List.mem_append_left _
          (List.mem_map_of_mem (List.mem_range.mpr lt)), rfl⟩
      | succ k =>
        split
        · obtain ⟨e, mem, eq⟩ := ih (size := size + o'.count) one two
          exact ⟨e, List.mem_append_right _ mem, eq⟩
        · exact ih one two

private theorem results_holds {os : List Object} {size : Nat} (_ : Layout W.place p shapes)
    (parts : Parts W shapes (c.place back r) (os.map Callee.shape) qs) (clean : neat os qs = true)
    (found : ∀ (j : Nat) (x : Word), (gathered (·.written) r m os)[j]? = some x →
      pick (t.words W.calls W.inputs) (size + j) = some x) :
    ∀ e ∈ results size os qs, ∀ s, shapes[e.1.range]? = some s →
      8 * (e.1.offset / 8) < s.size →
      e.2.Holds W t (Slots.bytes W m s (e.1.offset / 8)) := by
  induction os generalizing qs size with
  | nil =>
    intro e mem
    contradiction
  | cons o os ih =>
    cases parts with
    | cons one rest =>
      rename_i q qs
      obtain ⟨s', one⟩ := one
      intro e mem s range inside
      unfold results at mem
      rw [gathered, List.flatMap_cons] at found
      split at mem
      · rename_i own
        rw [own] at found
        dsimp only at found
        rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨k, lt, rfl⟩ := List.mem_map.mp mem
          have lt := List.mem_range.mp lt
          obtain rfl : s' = s := Option.some.inj (one.range.symm.trans range)
          have bound := one.bound
          obtain ⟨short, aligned⟩ := neat_get (k := 0) clean rfl rfl
          change q.offset + o.size ≤ s'.size at bound
          have within := Object.bound lt
          have word := found k _ (by
            rw [List.getElem?_append_left (by simpa using lt), Object.wordsAt_get lt])
          have start : o.address r = s'.start W.place + BitVec.ofNat 64 q.offset := one.start
          dsimp only [resultSlot]
          cases half : (q.offset % 8).beq 4
          · have whole : q.offset % 8 = 0 := aligned.resolve_right fun four => by
              rw [four.2.2.2] at half
              contradiction
            have at_ : 8 * ((q.offset + 8 * k) / 8) = q.offset + 8 * k := by omega
            refine Slot.first_holds (Object.width_pos lt) (Object.width_le short) ?_
            change pick _ _ = some (readLE _ (BitVec.ofNat 64 (8 * ((q.offset + 8 * k) / 8))) _)
            rw [at_, Shape.read_view (by omega), word, start, BitVec.add_assoc, ← BitVec.ofNat_add]
          · have half := Nat.eq_of_beq_eq_true half
            obtain ⟨none, four, -, -⟩ := aligned.resolve_left (by omega)
            have count : o.count = 1 := by rw [Object.count, four, none]
            obtain rfl : k = 0 := by omega
            have width : o.width 0 = 4 := by rw [Object.width, none]; exact four
            have at_ : 8 * ((q.offset + 8 * 0) / 8) + 4 = q.offset := by omega
            refine Slot.second_holds ?_
            change pick _ _ =
              some (readLE _ (BitVec.ofNat 64 (8 * ((q.offset + 8 * 0) / 8)) + BitVec.ofNat 64 4) _)
            rw [← BitVec.ofNat_add, at_, Shape.read_view (by omega), word, width, start,
              Nat.mul_zero, BitVec.add_zero]
        · refine ih rest (neat_rest clean) (fun j x eq => ?_) e mem s range inside
          have := found (o.count + j) x (by
            rw [List.getElem?_append_right (by simp), Object.wordsAt_length,
              Nat.add_sub_cancel_left]
            exact eq)
          rwa [Nat.add_assoc]
      · rename_i own
        rw [own] at found
        exact ih rest (neat_rest clean) found e mem s range inside

private theorem read_same {a : Word} {n : Nat} (same : ∀ b < n,
    m' (a + BitVec.ofNat 64 b) = m (a + BitVec.ofNat 64 b)) : readLE m' a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [readLE, readLE, ih fun b lt => same b (by omega), same n (by omega)]

/-- The bytes outside the changed ranges are the same. -/
private theorem outside (layout : Layout W.place p shapes)
    (parts : Parts W shapes (c.place back r) c.shapes qs)
    (rest : ∀ x, (∀ s ∈ c.shapes, s.writable = true →
      s.size ≤ (x - s.start (c.place back r)).toNat) → m' x = m x)
    {i j : Nat} (range : shapes[i]? = some s) (here : 8 * j < s.size)
    (free : ∀ (k : Nat) (need : Shape) (q : Place), c.shapes[k]? = some need → qs[k]? = some q →
      need.writable = true → q.range = i → 8 * j + 8 ≤ q.offset ∨ q.offset + need.size ≤ 8 * j) :
    Slots.bytes W m' s j = Slots.bytes W m s j := by
  refine read_same fun b lt => ?_
  rw [← BitVec.ofNat_add]
  have fits := Nat.le_trans (Nat.le_add_left _ _) (layout.fits _ _ range).readable.1
  unfold Shape.view
  split
  · rename_i inside
    rw [BitVec.toNat_ofNat] at inside
    refine rest _ fun need mem own => ?_
    obtain ⟨k, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨q, s', here', part⟩ := parts.get at_
    have bound := part.bound
    have large := Nat.le_trans (Nat.le_add_left _ _) (layout.fits _ _ part.range).readable.1
    rw [part.start]
    by_cases same : q.range = i
    · obtain rfl : s = s' := Option.some.inj (range.symm.trans (same ▸ part.range))
      rw [gap, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have := free k need q at_ here' own same
      omega
    · have away := layout.apart _ _ _ _ part.range range same (part.writable own)
      rw [Nat.mod_eq_of_lt (by omega)] at inside
      exact away.storeField _ _ bound _ inside
  · rfl

/-- No range starts at the return address. -/
theorem Callee.start_same {need : Shape} (mem : need ∈ c.shapes) (a b : Word) :
    need.start (c.place a r) = need.start (c.place b r) := by
  rcases List.mem_cons.mp mem with rfl | mem
  · rfl
  · obtain ⟨o, -, rfl⟩ := List.mem_map.mp mem
    rfl

/-- The effect of a call. -/
theorem Callee.call_holds (layout : Layout W.place p shapes) (sound : t.Sound W.inputs)
    (regs : ∀ i, (reg i).Holds W t (r i)) (held : slots.Holds W t shapes m)
    (h : c.call shapes t reg slots = .ok (t', slots', res)) :
    Layout (c.place back r) p c.shapes ∧ c.Same r ∧ ∀ r' m', c.Done (W.calls c.number) r m r' m' →
      slots'.Holds W t' shapes m' ∧ ∀ i, c.result = some i → res.Holds W t' (r' i) := by
  obtain ⟨⟨q, qs⟩, reached, h⟩ := Result.of_bind h
  have parts := Callee.reach_holds (back := back) regs reached
  dsimp only at h
  split at h
  · contradiction
  rename_i clear
  split at h
  · contradiction
  rename_i equal
  rw [Bool.and_eq_true, Bool.and_eq_true] at equal
  obtain ⟨⟨clean, equal⟩, fixed⟩ := equal
  obtain ⟨⟨t1, xs⟩, first, h⟩ := Result.of_bind h
  obtain ⟨ys, second, h⟩ := Result.of_bind h
  rw [forceOperands_eq, forceNat_eq] at h
  refine ⟨parts.layout layout clear, ⟨fun e mem => ?_, fun e mem => ?_⟩, fun r' m' done => ?_⟩
  · have same := List.all_eq_true.mp equal e mem
    exact Content.beq_holds same (regs _) (regs _)
  · have value := List.all_eq_true.mp fixed e mem
    have known : (Content.const e.2).Holds W t (BitVec.ofNat 64 e.2) := by
      change _ = W.base 0 + BitVec.ofNat 64 e.2
      rw [W.origin]
      exact (BitVec.zero_add _).symm
    exact Content.beq_holds value (regs _) known
  have grown := grabAll_grows first
  have values : Operand.values (t1.words W.calls W.inputs) (List.append xs ys) =
      some (c.args r m) :=
    values_append (grabAll_holds sound held (List.forall₂_cons.mp parts).2 clean first)
      (grabScalars_holds (fun i => (regs i).later grown.extends) second)
  have number : (gathered (·.written) r m' c.objects).length = c.width := written_length _
  -- The results in memory for a log that contains all of them.
  have memory {n : Nat} (le : c.width ≤ n) : (c.after slots t1.size q qs).Holds W
      (emit t1 c.number (List.append xs ys) n) shapes m' := by
    have grown' : t1.Grows (emit t1 c.number (List.append xs ys) n) := emit_grows
    refine Slots.setAll_holds _ _ (fun i s j range inside => ?_) ?_
    · by_cases blanked : q.range = i ∧ q.offset / 8 ≤ j ∧ j < q.offset / 8 + c.frame
      · refine .inr ?_
        rw [Slots.nth_forget, ite_eq_left blanked]
        exact Slots.unknown_holds
      by_cases touched : ∃ (k : Nat) (need : Shape) (q' : Place), c.shapes[k]? = some need ∧
          (q :: qs)[k]? = some q' ∧ need.writable = true ∧ q'.range = i ∧ q'.offset < 8 * j + 8 ∧
            8 * j < q'.offset + need.size
      · refine .inl ?_
        obtain ⟨k, need, q', at_, here, own, rfl, low, high⟩ := touched
        obtain ⟨q'', _, here', part⟩ := parts.get at_
        obtain rfl : q' = q'' := Option.some.inj (here.symm.trans here')
        have aligned := part.part
        cases k with
        | zero =>
          cases at_
          cases here
          change q.offset % 16 = 0 at aligned
          change 8 * j < q.offset + 8 * c.frame at high
          exact absurd ⟨rfl, by omega, by omega⟩ blanked
        | succ k =>
          obtain ⟨o, one, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans at_)
          have aligned := (neat_get clean one here).2
          change 8 * j < q'.offset + o.size at high
          have covered : 8 * (j - q'.offset / 8) < o.size ∧
              (q'.offset + 8 * (j - q'.offset / 8)) / 8 = j := by
            rcases aligned with whole | ⟨none, four, part_, half⟩
            · omega
            · have small : o.size = 4 := by
                simp only [Object.size, Object.rest, four, part_, none]
              omega
          obtain ⟨e, mem, eq⟩ := results_touch (size := t1.size) (l := j - q'.offset / 8) one here
            own (Object.covers (neat_get clean one here).1 covered.1)
          refine ⟨e, mem, by rw [eq], ?_⟩
          rw [eq]
          exact covered.2
      · refine .inr ?_
        rw [Slots.nth_forget, ite_eq_right blanked]
        rw [outside (m' := m') (m := m) layout parts (fun x away => done.rest x
            fun need mem own => Callee.start_same mem back 0 ▸ away need mem own) range inside
            fun k need q' at_ here own eq => ?_]
        · exact (held i s range j inside).later (grown.trans grown').extends
        · by_contra! no
          exact touched ⟨k, need, q', at_, here, own, eq, no.1, no.2⟩
    · intro e mem s range inside
      refine results_holds layout (List.forall₂_cons.mp parts).2 clean (fun j x eq => ?_) e mem s
        range inside
      have lt := (List.getElem?_eq_some_iff.mp eq).1
      rw [emit_holds (grown.sound sound) values (by omega)]
      refine congrArg some (done.outs j x ?_).symm
      rw [outs, List.getElem?_append_left lt]
      exact eq
  split at h
  · rename_i i result
    cases h
    refine ⟨memory (Nat.le_succ _), fun i' eq => ?_⟩
    obtain rfl := Option.some.inj (result.symm.trans eq)
    change pick _ _ = _
    rw [emit_holds (grown.sound sound) values (Nat.lt_succ_self _)]
    refine congrArg some (done.outs _ _ ?_).symm
    rw [outs, List.getElem?_append_right (by omega), number, Nat.sub_self, result]
    rfl
  · rename_i result
    cases h
    refine ⟨memory (Nat.le_refl _), fun i eq => ?_⟩
    rw [result] at eq
    contradiction

theorem Callee.call_grows (h : c.call shapes t reg slots = .ok (t', slots', res)) :
    t.Grows t' := by
  obtain ⟨⟨q, qs⟩, reached, h⟩ := Result.of_bind h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  obtain ⟨⟨t1, xs⟩, first, h⟩ := Result.of_bind h
  obtain ⟨ys, second, h⟩ := Result.of_bind h
  rw [forceOperands_eq, forceNat_eq] at h
  split at h <;>
  · cases h
    exact (grabAll_grows first).trans emit_grows

end BtcLean.Impl.ISA.Tape
