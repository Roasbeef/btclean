import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemd
import BtcLean.Impl.ISA.Core.RipemdState

/-!
  # Entry to the linked RV64 Core RIPEMD-160 constructor

  The second constructor uses the same guard through a
  different PC-relative load.

  Checked claims:
  * The checked save protects the same guard on the new frame.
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


/-- The linked constructor dereferences its guard pointer and
saves the guard eight bytes above the adjusted stack pointer. -/
theorem ripemdPrologue (mapped : Text.Mapped coreRV64Ripemd160CtorBase coreRV64Ripemd160Ctor m)
    (ex : TextAccess permissions coreRV64Ripemd160CtorBase coreRV64Ripemd160Ctor.size)
    (top : r 2 = child sp)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64Ripemd160CtorBase, r, m⟩ (fun t =>
      t.pc = coreRV64Ripemd160CtorBase + 14 ∧ t.regs 2 = child sp + -32 ∧
      t.regs 14 = 0x6028 ∧ t.regs 1 = r 1 ∧ t.regs 10 = r 10 ∧
      (∀ j, j ∉ [2, 14, 15] → t.regs j = r j) ∧
      t.mem = store64 m (child sp + -24) 0xc0ffee) := by
  rv_window mapped ex
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  change readLE m (coreRV64Ripemd160CtorBase + 0x6a517c#64) 8 = 0x6028 at cell
  rw [cell, guard, top]
  refine ⟨access (by decide), access (by decide), ?_⟩
  refine resumeStore ex ⟨by decide, writable (by decide) (by decide)⟩ mapped ?_
  intro code
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
