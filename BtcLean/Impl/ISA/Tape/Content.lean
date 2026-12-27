import BtcLean.Impl.ISA.Tape.Fold
import BtcLean.Impl.ISA.Tape.Log
import BtcLean.Impl.ISA.Tape.Part
import BtcLean.Impl.ISA.Tape.Register
import BtcLean.Impl.ISA.Tape.World
import Std.Tactic.BVDecide

/-!
  # Symbolic contents of a register

  A register holds a word of the log, an address or something unknown. An address is a base with
  a known offset. Offsets from base 0 are constants.

  Checked claims:
  * The result of an operation on symbolic contents describes the result of the machine.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect (Assignment forceNat forceNat_eq)

/-- The base addresses, for the memory ranges of the run. -/
def World.place (W : World) : Assignment := ⟨fun _ => 0, W.base, W.origin⟩

namespace Content

/-- The concrete contents fit the description. -/
def Holds (W : World) (t : Log) (w : Word) : Content → Prop
  | top => True
  | addr b off => w = W.base b + BitVec.ofNat 64 off
  | word i => pick (t.words W.calls W.inputs) i = some w
  | low x => x.value (t.words W.calls W.inputs) = some (part 0 32 w)

/-- A constant. -/
def const (c : Nat) : Content := addr 0 c

/-- The word as an operand. -/
def operand : Content → Option Operand
  | top => none
  | addr b off => match b.beq 0 with
    | true => some (.const off)
    | false => none
  | word i => some (.node i)
  | low _ => none

/-- Compare two descriptions. -/
def beq : Content → Content → Bool
  | addr p i, addr q j => p.beq q && i.beq j
  | word i, word j => i.beq j
  | _, _ => false

/-- The second description follows from the first. -/
def fits (a : Content) : Content → Bool
  | top => true
  | b => a.beq b

/-- Evaluate a description. -/
def force {α : Type} : Content → (Content → α) → α
  | top, k => k top
  | addr b off, k => forceNat b fun b => forceNat off fun off => k (addr b off)
  | word i, k => forceNat i fun i => k (word i)
  | low (.node i), k => forceNat i fun i => k (low (.node i))
  | low (.const c), k => forceNat c fun c => k (low (.const c))

/-- Write down an operation. -/
def record (t : Log) (op : Operation) : Log × Content :=
  forceNat t.size fun n => (⟨op :: t.ops, n + 1⟩, word n)

/-- An operation on two registers. -/
def binary (t : Log) (op : Binary) (a b : Content) : Log × Content :=
  match a.operand, b.operand with
  | some x, some y => match fold op x y with
    | some (.const c) => forceNat c fun c => (t, const c)
    | some (.node i) => (t, word i)
    | none => record t (.binary op x y)
  | _, _ => (t, top)

/-- The sum of two registers. -/
def plus (t : Log) (a b : Content) : Log × Content := match a, b with
  | addr p i, addr q j => match q.beq 0 with
    | true => forceNat ((i + j) % 0x10000000000000000) fun k => (t, addr p k)
    | false => match p.beq 0 with
      | true => forceNat ((i + j) % 0x10000000000000000) fun k => (t, addr q k)
      | false => (t, top)
  | a, b => binary t .add a b

/-- The difference of two registers. -/
def minus (t : Log) (a b : Content) : Log × Content := match a, b with
  | addr p i, addr q j => match q.beq 0 with
    | true =>
      forceNat ((i + (0x10000000000000000 - j % 0x10000000000000000)) % 0x10000000000000000)
        fun k => (t, addr p k)
    | false => match p.beq q with
      | true =>
        forceNat ((i + (0x10000000000000000 - j % 0x10000000000000000)) % 0x10000000000000000)
          fun k => (t, addr 0 k)
      | false => (t, top)
  | a, b => binary t .sub a b

/-- Some results for operands with a common description. -/
def settle (op : Binary) (a b : Content) : Option Nat := match op with
  | .xor => match a.beq b with
    | true => some 0
    | false => none
  | .less => match a.beq b with
    | true => some 0
    | false => none
  | .equal => match a, b with
    | addr p i, addr q j => match p.beq q with
      | true => some (bitNat ((i % 0x10000000000000000).beq (j % 0x10000000000000000)))
      | false => none
    | a, b => match a.beq b with
      | true => some 1
      | false => none
  | _ => none

/-- The result of an operation. -/
def apply (t : Log) (op : Binary) (a b : Content) : Log × Content := match op with
  | .add => plus t a b
  | .sub => minus t a b
  | op => match settle op a b with
    | some c => (t, const c)
    | none => binary t op a b

/-- The new log continues the old one, and the contents describe a word. -/
structure Gives (W : World) (t : Log) (r : Log × Content) (w : Word) : Prop where
  /-- The log continues. -/
  more : t.Extends W.calls W.inputs r.1
  /-- Its size is correct. -/
  sound : r.1.Sound W.inputs
  /-- The contents describe the word. -/
  holds : r.2.Holds W r.1 w

variable {W : World} {t t' : Log} {a b : Content} {v w : Word} {x y : Operand} {op : Binary}

private theorem nothing_add (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The contents describe the same word in a longer log. -/
theorem Holds.later (h : a.Holds W t w) (more : t.Extends W.calls W.inputs t') :
    a.Holds W t' w := by
  cases a with
  | top => trivial
  | addr b off => exact h
  | word i => exact more _ _ h
  | low x =>
    cases x with
    | node i => exact more _ _ h
    | const c => exact h

theorem force_eq {α : Type} (a : Content) (k : Content → α) : a.force k = k a := by
  cases a with
  | low x => cases x <;> simp only [force, forceNat_eq]
  | _ => simp only [force, forceNat_eq]

theorem eq_of_beq (h : a.beq b = true) : a = b := by
  unfold beq at h
  split at h
  · rw [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
  · rw [Nat.eq_of_beq_eq_true h]
  · contradiction

/-- Two registers with the same description have the same contents. -/
theorem beq_holds {v w : Word} (h : a.beq b = true) (one : a.Holds W t v) (two : b.Holds W t w) :
    v = w := by
  obtain rfl := eq_of_beq h
  cases a with
  | top => contradiction
  | addr b off => exact one.trans two.symm
  | word i => exact Option.some.inj (one.symm.trans two)
  | low x => contradiction

/-- A weaker description fits the same contents. -/
theorem fits_holds (h : a.fits b = true) (held : a.Holds W t w) : b.Holds W t w := by
  unfold fits at h
  split at h
  · trivial
  · exact eq_of_beq h ▸ held

/-- A constant describes itself. -/
theorem const_holds (c : Nat) : (const c).Holds W t (BitVec.ofNat 64 c) := by
  change _ = W.base 0 + _
  rw [W.origin]
  exact (BitVec.zero_add _).symm

/-- An operand has the described word as its value. -/
theorem operand_value (h : a.operand = some x) (held : a.Holds W t w) :
    x.value (t.words W.calls W.inputs) = some w := by
  unfold operand at h
  split at h
  · contradiction
  · split at h
    · rename_i zero
      cases h
      rw [Holds, Nat.eq_of_beq_eq_true zero, W.origin, nothing_add] at held
      exact congrArg some held.symm
    · contradiction
  · cases h
    exact held
  · contradiction

/-- An operand describes its value. -/
def ofOperand : Operand → Content
  | .node i => word i
  | .const c => const c

theorem ofOperand_holds (h : x.value (t.words W.calls W.inputs) = some w) :
    (ofOperand x).Holds W t w := by
  cases x with
  | node i => exact h
  | const c =>
    cases h
    exact const_holds c

/-- Nothing new. -/
theorem Gives.here (sound : t.Sound W.inputs) (h : a.Holds W t w) : Gives W t (t, a) w :=
  ⟨.refl, sound, h⟩

/-- Continue with the result of a step. -/
theorem Gives.next {r : Log × Content} {f : Log → Content → Log × Content} (one : Gives W t r v)
    (two : t.Extends W.calls W.inputs r.1 → r.1.Sound W.inputs → r.2.Holds W r.1 v →
      Gives W r.1 (f r.1 r.2) w) : Gives W t (Log.next r f) w :=
  have last := two one.more one.sound one.holds
  ⟨one.more.trans last.more, last.sound, last.holds⟩

/-- A new operation describes its result. -/
theorem record_gives {op : Operation} (sound : t.Sound W.inputs)
    (value : op.value W.calls (t.words W.calls W.inputs) = some w) :
    Gives W t (record t op) w := by
  unfold record
  rw [forceNat_eq]
  exact ⟨Log.write_extends (op := op), sound.write (op := op), Log.write_last sound value⟩

/-- The result of an operation on two words. -/
theorem binary_gives (sound : t.Sound W.inputs) (ha : a.Holds W t v) (hb : b.Holds W t w) :
    Gives W t (binary t op a b) (op.apply v w) := by
  unfold binary
  split
  · rename_i x y hx hy
    have vx := operand_value hx ha
    have vy := operand_value hy hb
    split
    · rename_i c eq
      rw [forceNat_eq]
      exact .here sound (Option.some.inj (fold_value eq vx vy) ▸ const_holds c)
    · rename_i i eq
      exact .here sound (fold_value eq vx vy)
    · exact record_gives sound (by rw [Operation.value, vx, vy])
  · exact .here sound trivial

private theorem offset_sum (i j : Nat) : BitVec.ofNat 64 ((i + j) % 0x10000000000000000) =
    BitVec.ofNat 64 i + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem offset_difference (i j : Nat) :
    BitVec.ofNat 64 ((i + (0x10000000000000000 - j % 0x10000000000000000)) %
      0x10000000000000000) = BitVec.ofNat 64 i - BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem base_zero {p : Nat} (zero : p.beq 0 = true) : W.base p = 0 := by
  rw [Nat.eq_of_beq_eq_true zero, W.origin]

/-- The sum. -/
theorem plus_gives (sound : t.Sound W.inputs) (ha : a.Holds W t v) (hb : b.Holds W t w) :
    Gives W t (plus t a b) (v + w) := by
  unfold plus
  split
  · rw [Holds] at ha hb
    split
    · rename_i zero
      rw [forceNat_eq]
      refine .here sound ?_
      rw [Holds, ha, hb, base_zero zero, nothing_add, offset_sum, BitVec.add_assoc]
    · split
      · rename_i zero
        rw [forceNat_eq]
        refine .here sound ?_
        rw [Holds, ha, hb, base_zero zero, nothing_add, offset_sum]
        ac_rfl
      · exact .here sound trivial
  · exact binary_gives sound ha hb

/-- The difference. -/
theorem minus_gives (sound : t.Sound W.inputs) (ha : a.Holds W t v) (hb : b.Holds W t w) :
    Gives W t (minus t a b) (v - w) := by
  unfold minus
  split
  · rw [Holds] at ha hb
    split
    · rename_i zero
      rw [forceNat_eq]
      refine .here sound ?_
      rw [Holds, ha, hb, base_zero zero, nothing_add, offset_difference,
        BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    · split
      · rename_i same
        rw [forceNat_eq]
        refine .here sound ?_
        rw [Holds, ha, hb, Nat.eq_of_beq_eq_true same, W.origin, nothing_add,
          offset_difference]
        generalize W.base _ = z
        generalize BitVec.ofNat 64 _ = i
        generalize BitVec.ofNat 64 _ = j
        bv_decide
      · exact .here sound trivial
  · exact binary_gives sound ha hb

theorem settle_value {c : Nat} (h : settle op a b = some c) (ha : a.Holds W t v)
    (hb : b.Holds W t w) : op.apply v w = BitVec.ofNat 64 c := by
  unfold settle at h
  split at h
  · split at h
    · rename_i same
      cases h
      rw [beq_holds same ha hb]
      exact BitVec.xor_self
    · contradiction
  · split at h
    · rename_i same
      cases h
      rw [beq_holds same ha hb]
      change bit (Nat.blt w.toNat w.toNat) = _
      rw [show Nat.blt w.toNat w.toNat = false from Bool.eq_false_iff.mpr fun lt =>
        absurd (Nat.blt_eq.mp lt) (Nat.lt_irrefl _)]
      rfl
    · contradiction
  · split at h
    · rename_i p i q j
      split at h
      · rename_i same
        cases h
        obtain rfl := Nat.eq_of_beq_eq_true same
        rw [Holds] at ha hb
        have eq : (v == w) = (i % 0x10000000000000000).beq (j % 0x10000000000000000) := by
          rw [ha, hb, Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, BitVec.add_right_inj,
            ← BitVec.toNat_inj]
          simp
        rw [show Binary.equal.apply v w = Tape.bit (v == w) from rfl]
        rw [eq]
        cases (i % 0x10000000000000000).beq (j % 0x10000000000000000) <;> rfl
      · contradiction
    · split at h
      · rename_i same
        cases h
        rw [beq_holds same ha hb]
        change bit (w == w) = _
        rw [beq_self_eq_true]
        rfl
      · contradiction
  · contradiction

/-- The contents describe the result of the operation. -/
theorem apply_gives (sound : t.Sound W.inputs) (ha : a.Holds W t v) (hb : b.Holds W t w) :
    Gives W t (apply t op a b) (op.apply v w) := by
  unfold apply
  split
  · exact plus_gives sound ha hb
  · exact minus_gives sound ha hb
  · split
    · rename_i c eq
      rw [settle_value eq ha hb]
      exact .here sound (const_holds c)
    · exact binary_gives sound ha hb

theorem record_grows {op : Operation} : t.Grows (record t op).1 := by
  unfold record
  rw [forceNat_eq]
  exact Log.write_grows

theorem binary_grows : t.Grows (binary t op a b).1 := by
  unfold binary
  split
  · split
    · rw [forceNat_eq]
      exact .refl
    · exact .refl
    · exact record_grows
  · exact .refl

/-- An operation continues the log. -/
theorem apply_grows : t.Grows (apply t op a b).1 := by
  unfold apply
  split
  · unfold plus
    split
    · split
      · rw [forceNat_eq]
        exact .refl
      · split
        · rw [forceNat_eq]
          exact .refl
        · exact .refl
    · exact binary_grows
  · unfold minus
    split
    · split
      · rw [forceNat_eq]
        exact .refl
      · split
        · rw [forceNat_eq]
          exact .refl
        · exact .refl
    · exact binary_grows
  · split
    · exact .refl
    · exact binary_grows

end Content

end BtcLean.Impl.ISA.Tape
