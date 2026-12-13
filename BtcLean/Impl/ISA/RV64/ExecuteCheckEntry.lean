import BtcLean.Impl.ISA.RV64.ExecuteCondition

/-!
  # The RV64 final script checks before PopBool

  With two completed scripts, no witness program and a nil Taproot
  context, the caller needs the top item as a Boolean. The stack has
  one element, so either clean-stack branch reaches PopBool.

  Checked claims:
  * The linked check saves its return link after the stack guard.
  * A completed plain script with one item calls PopBool on the
    main stack for either value of the CLEANSTACK flag.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp vm ra main : Word}

/-- The final condition check reserves 48 bytes and saves its link. -/
theorem conditionEntry
    (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (safe : DisjointRead sp 48 btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (write : Span p.writable sp 48) (align : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 48) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 48).toNat) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckErrorConditionBase + 36 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.mem = storeLE 8 m (sp + 0#64) (r 1)) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block image
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl⟩

/-- No Taproot shortcut, unfinished script or witness stack error
applies at the final check of a completed plain script. -/
theorem conditionPlain
    (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (last : r 11 = 1) (plain : Plain m vm 2) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + 36, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckErrorConditionBase + 166 ∧ t.regs 2 = r 2 ∧
      t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.regs 5 = 0 ∧ t.regs 6 = 1 ∧ t.mem = m) := by
  obtain ⟨index, size, _, legacy, tap⟩ := plain
  rv_block mapped
  rw [ptr, tap]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  rw [ptr, index, size]
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [last, ite_eq_right (by decide)]
  rv_block mapped
  rw [ptr, legacy]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, ptr, rfl, rfl, rfl⟩

/-- Depth one passes the clean-stack check both with and without
the verification flag. -/
theorem cleanOne
    (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (last : r 6 = 1)
    (one : readLE m (vm + 296) 8 = 1) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + 166, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckErrorConditionBase + 264 ∧ t.regs 2 = r 2 ∧
      t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.mem = m) := by
  rv_block mapped
  rw [ptr, last]
  refine ⟨?_, ?_⟩
  · simpa using Spend.rvSlot read align (off := 0) (n := 4) (by decide) (by decide) (by decide)
  rw [ite_eq_right (by decide)]
  rv_block mapped
  generalize (_ == (0 : Word)) = clean
  cases clean
  case true => exact ⟨_, .refl, rfl, rfl, rfl, ptr, rfl⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [ptr, one]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, ptr, rfl⟩

/-- Main depth one directs the final check to PopBool. -/
theorem checkPop
    (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (one : readLE m (vm + 296) 8 = 1) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + 264, r, m⟩ (fun t =>
      t.pc = btcdRV64PopBoolBase ∧ t.regs 1 = btcdRV64CheckErrorConditionBase + 282 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.mem = m) := by
  rv_block mapped
  rw [ptr, one]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [ptr]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
