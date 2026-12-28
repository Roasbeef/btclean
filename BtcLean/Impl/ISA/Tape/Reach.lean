import BtcLean.Impl.ISA.Tape.Callee
import BtcLean.Impl.ISA.Tape.Storage

/-!
  # The memory ranges of a called function

  Each object of the function is a part of a memory range of its caller. The search returns the
  part, and a test shows that no two parts overlap.

  Checked claims:
  * The function has the memory ranges that it needs.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Reflect (Assignment Shape Place Layout Result)

/-- Search the ranges for `need.size` bytes at an offset from a base. -/
def reach (base off : Nat) (need : Shape) : Nat → List Shape → Result Place
  | _, [] => .fail 30
  | i, s :: rest => match s.base.beq base && Nat.ble s.offset off &&
      Nat.ble (off + need.size) (s.offset + s.size) with
    | true => match (s.align % need.align).beq 0 && ((off - s.offset) % need.align).beq 0 &&
        (s.writable || !need.writable) with
      | true => .ok ⟨i, off - s.offset⟩
      | false => .fail 31
    | false => reach base off need (i + 1) rest

/-- The base and the offset of an address that lies some bytes below. -/
def anchor (below : Nat) : Content → Result (Nat × Nat)
  | .addr b off => match Nat.ble below off with
    | true => .ok (b, off - below)
    | false => .fail 32
  | _ => .fail 33

/-- The parts of the caller's ranges for some objects. -/
def reachAll (shapes : List Shape) (reg : Nat → Content) : List Object → Result (List Place)
  | [] => .ok []
  | o :: rest => (anchor 0 (reg o.reg)).bind fun (b, off) =>
    (reach b (off + o.offset) (Callee.shape o) 0 shapes).bind fun q =>
    (reachAll shapes reg rest).bind fun qs => .ok (q :: qs)

/-- The part for the stack area and the parts for the objects. -/
def Callee.reach (c : Callee) (shapes : List Shape) (reg : Nat → Content) :
    Result (Place × List Place) :=
  (anchor (8 * c.frame) (reg c.sp)).bind fun (b, off) =>
  (Tape.reach b off c.stack 0 shapes).bind fun q =>
  (reachAll shapes reg c.objects).bind fun qs => .ok (q, qs)

/-- Two parts do not overlap, or both are for reading. -/
def apart (s t : Shape) (q r : Place) : Bool :=
  !(s.writable || t.writable) || !q.range.beq r.range || Nat.ble (q.offset + s.size) r.offset ||
    Nat.ble (r.offset + t.size) q.offset

/-- A part does not overlap the others. -/
def apartAll (s : Shape) (q : Place) : List Shape → List Place → Bool
  | t :: ts, r :: rs => apart s t q r && apartAll s q ts rs
  | _, _ => true

/-- No two parts overlap. -/
def separate : List Shape → List Place → Bool
  | s :: ss, q :: qs => apartAll s q ss qs && separate ss qs
  | _, _ => true

/-- A part of a memory range. -/
structure Reached (A : Assignment) (shapes : List Shape) (need : Shape) (a : Word) (q : Place)
    (s : Shape) : Prop where
  /-- The range has this number. -/
  range : shapes[q.range]? = some s
  /-- The part starts at this address. -/
  start : a = s.start A + BitVec.ofNat 64 q.offset
  /-- The part ends inside the range. -/
  bound : q.offset + need.size ≤ s.size
  /-- The alignment of the range. -/
  align : s.align % need.align = 0
  /-- The alignment of the offset. -/
  part : q.offset % need.align = 0
  /-- A result needs a writable range. -/
  writable : need.writable = true → s.writable = true

variable {W : World} {t : Log} {p : Permissions} {shapes all : List Shape}
  {need need' s s' : Shape}
  {q q' : Place} {a b w back : Word} {c : Callee} {r : Nat → Word} {reg : Nat → Content}

/-- A successful search returns a part. -/
theorem reach_holds {base off : Nat} : ∀ {i : Nat} {shapes : List Shape},
    (∀ j, shapes[j]? = all[i + j]?) → reach base off need i shapes = .ok q →
      ∃ s, Reached W.place all need (W.base base + BitVec.ofNat 64 off) q s
  | _, [], _, h => by contradiction
  | i, s :: rest, same, h => by
    unfold reach at h
    split at h
    · rename_i inside
      split at h
      · rename_i fine
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at inside fine
        have low := Nat.ble_eq.mp inside.1.2
        have high := Nat.ble_eq.mp inside.2
        refine ⟨s, by have := same 0; simpa using this.symm, ?_, by dsimp only; omega,
          Nat.eq_of_beq_eq_true fine.1.1, Nat.eq_of_beq_eq_true fine.1.2,
          fun w => fine.2.resolve_right (by rw [w]; decide)⟩
        rw [Shape.start, Nat.eq_of_beq_eq_true inside.1.1, BitVec.add_assoc, ← BitVec.ofNat_add,
          Nat.add_sub_cancel' low]
        rfl
      · contradiction
    · exact reach_holds (fun j => by
        have := same (j + 1)
        rwa [List.getElem?_cons_succ, show i + (j + 1) = i + 1 + j by omega] at this) h

/-- The address of an anchor. -/
theorem anchor_holds {below : Nat} {v : Content} {base off : Nat} (held : v.Holds W t w)
    (h : anchor below v = .ok (base, off)) :
    w - BitVec.ofNat 64 below = W.base base + BitVec.ofNat 64 off := by
  unfold anchor at h
  split at h
  · split at h
    · rename_i le
      cases h
      have le := Nat.ble_eq.mp le
      rw [Content.Holds] at held
      rw [held, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
      congr 1
      rename_i off
      rw [BitVec.sub_eq_iff_eq_add, ← BitVec.ofNat_add, Nat.sub_add_cancel le]
    · contradiction
  · contradiction

/-- A part of a range has the permissions of the range. -/
theorem Reached.fits (h : Reached W.place shapes need a q s) (layout : Layout W.place p shapes)
    {A : Assignment} (at_ : need.start A = a) : need.Fits A p := by
  have whole := layout.fits _ _ h.range
  have sub {permit : Word → Prop} (span : Span permit (s.start W.place) s.size) :
      Span permit (need.start A) need.size := by
    rw [at_, h.start]
    exact span.field _ _ h.bound
  refine ⟨sub whole.readable, fun w => sub (whole.writable (h.writable w)), ?_⟩
  rw [at_, h.start, BitVec.toNat_add, BitVec.toNat_ofNat]
  have size := whole.readable.1
  have dvd : need.align ∣ (s.start W.place).toNat + q.offset :=
    Nat.dvd_add ((Nat.dvd_of_mod_eq_zero h.align).trans (Nat.dvd_of_mod_eq_zero whole.aligned))
      (Nat.dvd_of_mod_eq_zero h.part)
  have bound := h.bound
  rw [Nat.add_mod_mod]
  rcases Nat.lt_or_ge ((s.start W.place).toNat + q.offset) (2 ^ 64) with lt | ge
  · rw [Nat.mod_eq_of_lt lt]
    exact Nat.mod_eq_zero_of_dvd dvd
  · rw [show (s.start W.place).toNat + q.offset = 2 ^ 64 by omega, Nat.mod_self, Nat.zero_mod]

private theorem offsets_apart {x : Word} {i j n k : Nat} (le : i + n ≤ j ∨ j + k ≤ i)
    (one : i + n ≤ 2 ^ 64) (two : j + k ≤ 2 ^ 64) :
    DisjointRead (x + BitVec.ofNat 64 i) n (x + BitVec.ofNat 64 j) k := by
  intro l lt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, gap, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := j + l) (by omega)]
  rcases Nat.lt_or_ge i (2 ^ 64) with small | big
  · rw [Nat.mod_eq_of_lt small]
    omega
  · omega

/-- Parts that do not overlap. -/
theorem Reached.apart (h : Reached W.place shapes need a q s)
    (h' : Reached W.place shapes need' b q' s') (layout : Layout W.place p shapes)
    (clear : Tape.apart need need' q q' = true) (writes : need.writable = true) :
    DisjointRead a need.size b need'.size := by
  have own := h.writable writes
  have one := Nat.le_trans (Nat.le_add_left _ _) (layout.fits _ _ h.range).readable.1
  have two := Nat.le_trans (Nat.le_add_left _ _) (layout.fits _ _ h'.range).readable.1
  have bound := h.bound
  have bound' := h'.bound
  rw [h.start, h'.start]
  unfold Tape.apart at clear
  rw [writes, Bool.true_or, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.or_eq_true,
    Nat.ble_eq, Nat.ble_eq] at clear
  by_cases same : q.range = q'.range
  · obtain rfl : s = s' := Option.some.inj (h.range.symm.trans (same ▸ h'.range))
    refine offsets_apart ?_ (by omega) (by omega)
    rcases clear with (other | le) | le
    · rw [same, Nat.beq_refl] at other
      contradiction
    · exact .inl le
    · exact .inr le
  · exact ((layout.apart _ _ _ _ h.range h'.range same own).storeField _ _ bound).field _ _ bound'

/-- The parts for some ranges. -/
def Parts (W : World) (shapes : List Shape) (A : Assignment) : List Shape → List Place → Prop :=
  List.Forall₂ fun need q => ∃ s, Reached W.place shapes need (need.start A) q s

private theorem apart_symm (h : Tape.apart s s' q q' = true) : Tape.apart s' s q' q = true := by
  have beq : q'.range.beq q.range = q.range.beq q'.range := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq, eq_comm]
  unfold Tape.apart at h ⊢
  rw [Bool.or_comm s'.writable, beq, Bool.or_right_comm]
  exact h

private theorem apartAll_get {ss : List Shape} {qs : List Place} {j : Nat}
    (h : apartAll s q ss qs = true) (one : ss[j]? = some s') (two : qs[j]? = some q') :
    Tape.apart s s' q q' = true := by
  induction ss generalizing qs j with
  | nil => contradiction
  | cons t ss ih =>
    cases qs with
    | nil => contradiction
    | cons r qs =>
      rw [apartAll, Bool.and_eq_true] at h
      cases j with
      | zero =>
        cases one
        cases two
        exact h.1
      | succ j => exact ih h.2 one two

private theorem separate_get {ss : List Shape} {qs : List Place} {i j : Nat}
    (h : separate ss qs = true) (lt : i < j) (one : ss[i]? = some s) (two : ss[j]? = some s')
    (three : qs[i]? = some q) (four : qs[j]? = some q') : Tape.apart s s' q q' = true := by
  induction ss generalizing qs i j with
  | nil => contradiction
  | cons t ss ih =>
    cases qs with
    | nil => contradiction
    | cons r qs =>
      rw [separate, Bool.and_eq_true] at h
      cases j with
      | zero => contradiction
      | succ j =>
        cases i with
        | zero =>
          cases one
          cases three
          exact apartAll_get h.1 two four
        | succ i => exact ih h.2 (Nat.lt_of_succ_lt_succ lt) one two three four

/-- The part for one of the ranges. -/
theorem Parts.get {A : Assignment} {needs : List Shape} {qs : List Place} {i : Nat}
    (h : Parts W shapes A needs qs) (at_ : needs[i]? = some need) :
    ∃ q s, qs[i]? = some q ∧ Reached W.place shapes need (need.start A) q s := by
  induction h generalizing i with
  | nil => contradiction
  | cons one rest ih =>
    cases i with
    | zero =>
      cases at_
      obtain ⟨s, one⟩ := one
      exact ⟨_, s, rfl, one⟩
    | succ i => exact ih at_

/-- Separate parts have the layout that a function needs. -/
theorem Parts.layout {A : Assignment} {needs : List Shape} {qs : List Place}
    (h : Parts W shapes A needs qs) (layout : Layout W.place p shapes)
    (clear : separate needs qs = true) : Layout A p needs where
  fits i need at_ := by
    obtain ⟨q, s, -, one⟩ := h.get at_
    exact one.fits layout rfl
  apart i j need need' at_ at_' ne writes := by
    obtain ⟨q, s, here, one⟩ := h.get at_
    obtain ⟨q', s', here', two⟩ := h.get at_'
    refine one.apart two layout ?_ writes
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact separate_get clear lt at_ at_' here here'
    · exact apart_symm (separate_get clear gt at_' at_ here' here)

private theorem reachAll_holds (held : ∀ i, (reg i).Holds W t (r i)) :
    ∀ {os : List Object} {qs : List Place}, reachAll shapes reg os = .ok qs →
      Parts W shapes (c.place back r) (os.map Callee.shape) qs
  | [], qs, h => by
    cases h
    exact .nil
  | o :: rest, qs, h => by
    obtain ⟨⟨b, off⟩, one, h⟩ := Result.of_bind h
    obtain ⟨q, two, h⟩ := Result.of_bind h
    obtain ⟨qs', three, h⟩ := Result.of_bind h
    cases h
    obtain ⟨s, found⟩ := reach_holds (all := shapes) (by simp) two
    refine .cons ⟨s, ?_⟩ (reachAll_holds held three)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← anchor_holds (held o.reg) one] at found
    rw [show (Callee.shape o).start (c.place back r) = r o.reg - BitVec.ofNat 64 0 +
      BitVec.ofNat 64 o.offset from congrArg (· + _) (BitVec.sub_zero _).symm]
    exact found

/-- The parts for a function. -/
theorem Callee.reach_holds {q : Place} {qs : List Place} (held : ∀ i, (reg i).Holds W t (r i))
    (h : c.reach shapes reg = .ok (q, qs)) :
    Parts W shapes (c.place back r) c.shapes (q :: qs) := by
  obtain ⟨⟨b, off⟩, one, h⟩ := Result.of_bind h
  obtain ⟨q, two, h⟩ := Result.of_bind h
  obtain ⟨qs', three, h⟩ := Result.of_bind h
  cases h
  obtain ⟨s, found⟩ := Tape.reach_holds (all := shapes) (by simp) two
  refine .cons ⟨s, ?_⟩ (reachAll_holds held three)
  rw [← anchor_holds (held c.sp) one] at found
  rw [show c.stack.start (c.place back r) = r c.sp - BitVec.ofNat 64 (8 * c.frame) from
    BitVec.add_zero _]
  exact found

end BtcLean.Impl.ISA.Tape
