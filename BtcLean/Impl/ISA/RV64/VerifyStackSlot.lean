import BtcLean.Impl.ISA.RV64.VerifyStackRoom
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStores

/-!
  # The operands' array lies apart from the rest of memory

  The array's address depends on its capacity. These lemmas separate its
  slots from any range outside the pool of header arrays, for every capacity
  that the interpreter can reach.

  Checked claims:
  * The first two slots miss every range outside the header pool.
  * Every word of these slots is writable.
  * Separate fields of these slots do not meet.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open Core.SequencePool (headers headers_nat)
open VerifySequencePool (permissions)

variable [room : StackRoom (BitVec 64)] {off a : Word} {n k : Nat}

/-- The address of a field in the first two slots. -/
theorem slot_nat (low : off.toNat ≤ 48) :
    (headers room.slots + off).toNat = 0x4200000 + 32 * room.slots + off.toNat := by
  have few := room.few
  rw [BitVec.toNat_add, headers_nat few, Nat.mod_eq_of_lt (by omega)]

/-- A field of the first two slots misses every range outside the pool. -/
theorem slotAway (h : off.toNat + n ≤ 48 ∧ a.toNat + k ≤ 2 ^ 64 ∧
    (a.toNat + k ≤ 0x4200000 ∨ 0x4300000 ≤ a.toNat)) :
    DisjointRead (headers room.slots + off) n a k := by
  have few := room.few
  have loc := slot_nat (room := room) (off := off) (by omega)
  exact EngineWitness.separate (by omega) h.2.1 (by omega)

/-- The same separation, with the array's own address. -/
theorem baseAway (h : n ≤ 48 ∧ a.toNat + k ≤ 2 ^ 64 ∧
    (a.toNat + k ≤ 0x4200000 ∨ 0x4300000 ≤ a.toNat)) :
    DisjointRead (headers room.slots) n a k := by
  have := slotAway (room := room) (off := 0) (n := n) (a := a) (k := k)
    ⟨by simpa using h.1, h.2⟩
  rwa [show headers room.slots + 0 = headers room.slots from BitVec.add_zero _] at this

/-- Two separate fields of the first two slots do not meet. -/
theorem slotApart {far : Word} (h : off.toNat + n ≤ 48 ∧ far.toNat + k ≤ 48 ∧
    (off.toNat + n ≤ far.toNat ∨ far.toNat + k ≤ off.toNat)) :
    DisjointRead (headers room.slots + off) n (headers room.slots + far) k := by
  have few := room.few
  have one := slot_nat (room := room) (off := off) (by omega)
  have two := slot_nat (room := room) (off := far) (by omega)
  exact EngineWitness.separate (by omega) (by omega) (by omega)

/-- The first word of the array does not meet a later field. -/
theorem baseApart {far : Word} (h : n ≤ 48 ∧ far.toNat + k ≤ 48 ∧ n ≤ far.toNat) :
    DisjointRead (headers room.slots) n (headers room.slots + far) k := by
  have := slotApart (room := room) (off := 0) (n := n) (far := far) (k := k)
    ⟨by simpa using h.1, h.2.1, .inl (by simpa using h.2.2)⟩
  rwa [show headers room.slots + 0 = headers room.slots from BitVec.add_zero _] at this

/-- A later field does not meet the first word of the array. -/
theorem afterBase {far : Word} (h : k ≤ 48 ∧ far.toNat + n ≤ 48 ∧ k ≤ far.toNat) :
    DisjointRead (headers room.slots + far) n (headers room.slots) k := by
  have := slotApart (room := room) (off := far) (n := n) (far := 0) (k := k)
    ⟨h.2.1, by simpa using h.1, .inr (by simpa using h.2.2)⟩
  rwa [show headers room.slots + 0 = headers room.slots from BitVec.add_zero _] at this

/-- A range outside the pool misses every field of the first two slots. -/
theorem awaySlot (h : off.toNat + n ≤ 48 ∧ a.toNat + k ≤ 2 ^ 64 ∧
    (a.toNat + k ≤ 0x4200000 ∨ 0x4300000 ≤ a.toNat)) :
    DisjointRead a k (headers room.slots + off) n := by
  have few := room.few
  have loc := slot_nat (room := room) (off := off) (by omega)
  exact EngineWitness.separate h.2.1 (by omega) (by omega)

/-- A range outside the pool misses the start of the array. -/
theorem awayBase (h : n ≤ 48 ∧ a.toNat + k ≤ 2 ^ 64 ∧
    (a.toNat + k ≤ 0x4200000 ∨ 0x4300000 ≤ a.toNat)) :
    DisjointRead a k (headers room.slots) n := by
  have := awaySlot (room := room) (off := 0) (n := n) (a := a) (k := k)
    ⟨by simpa using h.1, h.2⟩
  rwa [show headers room.slots + 0 = headers room.slots from BitVec.add_zero _] at this

/-- Every word of the first two slots is writable. -/
theorem slotWritable (h : off.toNat % 8 = 0 ∧ off.toNat + 8 ≤ 48) :
    DataAccess permissions.writable (headers room.slots + off) 8 := by
  have few := room.few
  have loc := slot_nat (room := room) (off := off) (by omega)
  exact writableAt (by omega)

/-- The array's first word is writable. -/
theorem baseWritable : DataAccess permissions.writable (headers room.slots) 8 := by
  have := slotWritable (room := room) (off := 0) (by decide)
  rwa [show headers room.slots + 0 = headers room.slots from BitVec.add_zero _] at this

/-- Prove that a store goes to the frame, the pool or the array. -/
scoped macro (name := slotTactic) "slot_writable" : tactic =>
  `(tactic| first
    | exact writableAt (by decide) | exact baseWritable | exact slotWritable (by decide))

/-- Follow consecutive checked store blocks, as `rv_stores` does, when some of
the stores go to the array. -/
scoped macro "rv_slots " mapped:ident ex:ident " as " current:ident " with "
    "[" facts:ident,* "]" : tactic =>
  `(tactic|
    (simp (config := { failIfUnchanged := false }) only [$[$facts:term],*]
     refine resumeStore $ex (by slot_writable) $mapped ?_
     intro $current:ident
     rv_window $current $ex
     repeat
       simp (config := { failIfUnchanged := false }) only [$[$facts:term],*]
       refine resumeStore $ex (by slot_writable) $current ?_
       intro $current:ident
       rv_window $current $ex))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
