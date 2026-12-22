import BtcLean.Impl.ISA.RV64.VerifyKeyHashControl

/-!
  # The RV64 multiplier for the interpreter stack check

  Follow the read-only multiplier from its original loader
  segment, independently of the heap and the copied digest.

  Checked claims:
  * The pinned multiplier survives both scripts through HASH160.
  * All protected low reads outside the two stores remain unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (imageIndex readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)
open VerifySequenceFixture (regs outside)
open VerifyWitness (low)

/-- Checked instructions cannot overwrite the constant that
implements division by 24 in the vector depth check. -/
theorem readonlyInverse :
    Span (fun x => ¬permissions.writable x) coreRV64InverseThreeBase coreRV64InverseThree.size := by
  apply EngineWitness.interval (by decide)
  intro x lo hi
  change 0x8f44c8 ≤ x.toNat at lo
  change x.toNat < 0x8f44c8 + 8 at hi
  simp only [permissions]
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The stack-depth multiplier still has its linked value after
both unlocking pushes, the duplicate and all hash operations. -/
theorem HandlerHistory.inverse
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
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

/-- The original two-push caller retains the multiplier image. -/
theorem FromHandler.inverse
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    Text.Mapped coreRV64InverseThreeBase coreRV64InverseThree out.mem :=
  origin.history.inverse size

omit supplied in
/-- A low read outside the stack-end word still has its old value
when the caller finishes releasing the digest temporary. -/
theorem Stacked.read {p : Word} {n : Nat}
    (run : Stacked ptr address array fresh signature key out t)
    (held : Span live p n) (stack : DisjointRead (sp + 64) 8 p n)
    (slot : DisjointRead (headers 4 + 48) 24 p n) :
    readLE t.mem p n = readLE out.mem p n := by
  obtain ⟨_, copied, back⟩ := run.1
  exact copied.priorRead back (keepLow held) stack slot

omit supplied in
/-- The live interpreter code and multiplier can both be read
from their original mapped addresses after publication. -/
theorem Stacked.mapped {base : Word} {image : Array (BitVec 8)}
    (run : Stacked ptr address array fresh signature key out t)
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
