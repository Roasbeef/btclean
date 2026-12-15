import BtcLean.Impl.ISA.RV64.VerifyKeyHashAfterMemcpy

/-!
  # The RV64 capacity helper return

  Growth and single-byte insertion share the saved-word layout. The
  growth helper loads its own guard pointer and executes its own RET.

  Checked claims:
  * The saved registers and link are restored after a matching guard.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

/-- The checked epilogue compares the saved guard to the live one, reloads
the original register values and returns to the incoming even link. -/
theorem growthReturn (mapped : Text.Mapped coreRV64PrevectorChangeBase coreRV64PrevectorChange m)
    (ex : TextAccess permissions coreRV64PrevectorChangeBase coreRV64PrevectorChange.size)
    (kept : GrowthLive r q) (saved : InsertSaved r m)
    (top : r 2 = builderFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64PrevectorChangeBase + 46, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64PrevectorChangeBase coreRV64PrevectorChange.size) :=
    Need.some.mpr ex
  obtain ⟨link, s0, s1, s2, s3, s4, stored⟩ := saved
  obtain ⟨stack, _, ptr, high⟩ := kept
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack, ptr]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [stored, guard, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  iterate 6 refine ⟨access (by decide), ?_⟩
  rw [link, even, s0, s1, s2, s3, s4]
  exact ⟨rfl, ⟨rfl, top.symm, high 3 (by decide), high 4 (by decide), rfl, rfl, rfl, rfl, rfl,
    high 21 (by decide), high 22 (by decide), high 23 (by decide), high 24 (by decide),
    high 25 (by decide), high 26 (by decide), high 27 (by decide)⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
