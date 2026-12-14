import BtcLean.Impl.ISA.RV64.VerifyKeyHashShaBody

/-!
  # From the RV64 SHA-256 return to Write

  The interpreter subtracts the copied key's start from the
  end pointer, then passes that length to the linked method.

  Checked claims:
  * The checked call selects the receiver and the exact key slice.
  * The context, key and caller memory are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

/-- The constructor's writes fit in the joint callee and context
range below the active stack header. -/
theorem constructed_frame (m : Memory) :
    Scan.Framed m (constructed m) (child sp + -32) 1488 := by
  intro a n gap
  exact constructed_read m (by simpa using gap.storeField 0 32 (by decide))
    (gap.storeField 1384 104 (by decide))

/-- The checked loads and subtraction pass the complete top item
to Write with the saved receiver and the actual caller link. -/
theorem writeLink {live : Word → Prop} {array fresh : Word} {key : List UInt8}
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (exec : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (saved : r 8 = receiver) (slot : r 20 = array + 48)
    (heap : Core.Heap.Fresh live permissions.readable permissions.writable
      0 0 array 96)
    (item : Core.Output.Holds m (array + 48) fresh (fresh + word key.length) key) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 13000, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = coreRV64EvalScriptBase + 13016 ∧
      t.regs 10 = receiver ∧ t.regs 11 = fresh ∧ t.regs 12 = word key.length ∧
      (∀ j, j ∉ [1, 10, 11, 12] → t.regs j = r j) ∧ t.mem = m) := by
  have aligned : array.toNat % 8 = 0 := by have h := heap.2.2.1; omega
  rv_window mapped exec
  rw [slot, saved, BitVec.add_assoc]
  refine ⟨Spend.rvSlot heap.1.2.1 aligned (by decide) (by decide) (by decide),
    Spend.rvSlot heap.1.2.1 aligned (by decide) (by decide) (by decide), ?_⟩
  have last := item.1.2.1
  rw [BitVec.add_assoc] at last
  rw [item.1.1, last, BitVec.add_comm fresh, BitVec.add_sub_cancel]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
