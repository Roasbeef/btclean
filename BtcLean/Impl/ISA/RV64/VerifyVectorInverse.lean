import BtcLean.Impl.ISA.RV64.VerifyKeyHashInverse
import BtcLean.Impl.ISA.RV64.VerifyVectorStacked

/-!
  # The interpreter reciprocal table

  Checked claims:
  * The same DUP trace keeps the table live across the digest replacement.
  * The checked stack replacement frames protected words and executable images.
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
theorem VectorHandlerHistory.inverse
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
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
  obtain ⟨_, _, _, frame, _, _, _, _, _, _, sub, keep, first, step, after⟩ := origin
  have before := safe.mapped keep loaded
  intro i hi
  have left := (readonlyInverse.2 i hi)
  have gap : DisjointRead (child sp + -112) 112 coreRV64InverseThreeBase
      coreRV64InverseThree.size := away (by decide)
  have fit : i + 1 ≤ coreRV64InverseThree.size := hi
  have same := duplicateRead step ((safe.1.field i 1 fit).mono sub)
    (readonlyInverse.field i 1 fit) (gap.field i 1 fit)
  rw [readByte, readByte] at same
  have value := congrArg (BitVec.truncate 8) same
  simp [BitVec.zeroExtend, BitVec.truncate] at value
  exact (frame.byte (away (by decide)) (away (by decide)) hi).trans
    ((after.frame left).trans (value.trans ((first.frame left).trans (before i hi))))

omit supplied in
/-- A low read outside the stack-end word still has its old value
when the caller finishes releasing the digest temporary. -/
theorem VectorStacked.read {p : Word} {n : Nat}
    (run : VectorStacked ptr address array fresh signature key out t)
    (held : Span live p n) (stack : DisjointRead (sp + 64) 8 p n)
    (slot : DisjointRead (headers 4 + 48) 24 p n) :
    readLE t.mem p n = readLE out.mem p n := by
  obtain ⟨_, copied, back⟩ := run.1
  exact copied.priorRead back (keepLow held) stack slot

omit supplied in
/-- The live interpreter code and multiplier can both be read
from their original mapped addresses after publication. -/
theorem VectorStacked.mapped {base : Word} {image : Array (BitVec 8)}
    (run : VectorStacked ptr address array fresh signature key out t)
    (held : Span live base image.size) (stack : DisjointRead (sp + 64) 8 base image.size)
    (slot : DisjointRead (headers 4 + 48) 24 base image.size)
    (mapped : Text.Mapped base image out.mem) : Text.Mapped base image t.mem := by
  intro i hi
  have fit : i + 1 ≤ image.size := hi
  have same := run.read (held.field i 1 fit) (stack.field i 1 fit) (slot.field i 1 fit)
  rw [readByte, readByte] at same
  apply Eq.trans _ (mapped i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
