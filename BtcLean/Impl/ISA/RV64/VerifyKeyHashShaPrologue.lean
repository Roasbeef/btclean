import BtcLean.Impl.ISA.RV64.VerifyKeyHashConstructor

/-!
  # Entering the RV64 Core SHA-256 constructor

  The constructor has its own guard check. The caller's canary
  and the loaded reference to it survive context setup.

  Checked claims:
  * The linked prologue saves the current guard in the callee
    frame and retains the receiver, link and saved registers.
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

/-- After an allowed store, checked execution may resume using
the same loaded code. -/
theorem resumeStore {a pc base value : Word} {n : Nat} {image : Array (BitVec 8)}
    {post : State → Prop} (ex : TextAccess permissions base image.size)
    (ok : DataAccess permissions.writable a n) (mapped : Text.Mapped base image m)
    (run : Text.Mapped base image (storeLE n m a value) →
      CheckedArrives permissions ⟨pc, r, storeLE n m a value⟩ post) :
    DataAccess permissions.writable a n ∧
      CheckedArrives permissions ⟨pc, r, storeLE n m a value⟩ post := by
  refine ⟨ok, run ?_⟩
  intro i hi
  exact (ok.2.store_outside (permissions.protectedCode _ (ex.2.2 i hi)) m value).trans (mapped i hi)

/-- The linked constructor dereferences its guard pointer and
saves the guard eight bytes above the adjusted stack pointer. -/
theorem shaPrologue (mapped : Text.Mapped coreRV64Sha256CtorBase coreRV64Sha256Ctor m)
    (ex : TextAccess permissions coreRV64Sha256CtorBase coreRV64Sha256Ctor.size)
    (top : r 2 = child sp)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64Sha256CtorBase, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256CtorBase + 14 ∧ t.regs 2 = child sp + -32 ∧
      t.regs 14 = 0x6028 ∧ t.regs 1 = r 1 ∧ t.regs 10 = r 10 ∧
      (∀ j, j ∉ [2, 14, 15] → t.regs j = r j) ∧
      t.mem = store64 m (child sp + -24) 0xc0ffee) := by
  rv_window mapped ex
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  change readLE m (coreRV64Sha256CtorBase + 0x695f92#64) 8 = 0x6028 at cell
  rw [cell, guard, top]
  refine ⟨access (by decide), access (by decide), ?_⟩
  refine resumeStore ex ⟨by decide, writable (by decide) (by decide)⟩ mapped ?_
  intro code
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
