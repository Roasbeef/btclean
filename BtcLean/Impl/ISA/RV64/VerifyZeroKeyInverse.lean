import BtcLean.Impl.ISA.RV64.VerifyZeroKeyMove

/-!
  # The depth multiplier after a null duplicate

  Checked claims:
  * The linked constant survives both scripts and all four hash responses.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequenceFixture (imageIndex)

set_option maxRecDepth 65536

open VerifySequenceFixture (kept live)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (regs outside)
open VerifyWitness (low)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The stack-depth multiplier still has its linked value after
both unlocking pushes, the duplicate and all hash operations. -/
theorem EmptyHistory.inverse
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    Text.Mapped coreRV64InverseThreeBase coreRV64InverseThree out.mem := by
  let pk := 118 :: 169 :: 20 :: (hash ++ [136, 172])
  have small : pk.length ≤ 10000 := by simp [pk, size]
  have image : Text.Mapped coreRV64InverseThreeBase coreRV64InverseThree
      (VerifySequenceFixture.memory pk) :=
    EngineWitness.Segment.mappedWith (i := imageIndex coreRV64InverseThreeBase)
      (VerifySequenceFixture.ordered small) rfl
  have loaded := (Core.SplitScript.frame _ sig).mapped (Core.SplitScript.apart (by decide)) image
  have safe : Verify.Protected live sp low (regs 15) coreRV64InverseThreeBase
      coreRV64InverseThree.size := ⟨kept (by decide), away (by decide), outside (by decide)⟩
  obtain ⟨_, _, _, frame, _, _, _, _, _, _, _, _, _, sub, keep, first, step, after⟩ := origin
  have before := safe.mapped keep loaded
  intro i hi
  have left := (readonlyInverse.2 i hi)
  have fit : i + 1 ≤ coreRV64InverseThree.size := hi
  have same := emptyDuplicateRead step ((safe.1.field i 1 fit).mono sub)
    (readonlyInverse.field i 1 fit)
  rw [readByte, readByte] at same
  have value := congrArg (BitVec.truncate 8) same
  simp [BitVec.zeroExtend, BitVec.truncate] at value
  exact (frame.byte (away (by decide)) (away (by decide)) hi).trans
    ((after.frame left).trans (value.trans ((first.frame left).trans (before i hi))))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
