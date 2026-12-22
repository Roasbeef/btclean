import BtcLean.Impl.ISA.RV64.VerifyKeyHashTruePublish
import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultSelect

/-!
  # The RV64 true result under a selected calling frame

  Checked claims:
  * Both deletions and the byte allocation preserve the loaded image.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (headers payload reader)
open BtcLean.Impl.ISA.TokenizerImages
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open VerifyWitness (sp)
open Verify (child)
open Eval.Dup (LoopRegs)

variable {a b c d out x y z : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original verifier result fixes both input vectors, the
released storage, the new byte and the loop state after publication. -/
structure FramedDepth (hash signature key : List UInt8) (ptr address : Word) (v z : State)
    (ctx : LoopFrame) : Prop where
  /-- The reached helper writes a true byte. -/
  result : FramedResult hash signature key ptr address (headers 4) true v ctx
  /-- Both deletions precede a fresh allocation followed by checked publication. -/
  path : ∃ x w t, OperandsReleased signature key ptr address (headers 4) v x ∧
    CheckedTrace permissions x w ∧
    ResultAllocation (retained ptr address (headers 4) signature key) w t ∧
    CheckedTrace permissions t z
  /-- The loop continues at the position check. -/
  pc : z.pc = coreRV64EvalScriptBase + 508
  /-- The loop registers survive the complete sequence. -/
  kept : LoopRegs v.regs z.regs
  /-- The stack now contains the copied Boolean. -/
  mem : z.mem = trueStack v.mem

/-- Both deletions and the allocation preserve the original image
through the return to the position test. -/
theorem FramedDepth.image {ctx : LoopFrame}
    (h : FramedDepth hash signature key ptr address v z ctx) :
    ImageAt hash z.mem := by
  obtain ⟨x, w, t, released, steps, alloc, tail⟩ := h.path
  obtain ⟨_, first, last⟩ := released.path
  have state := (last.image (first.image h.result.active.image)).trace steps
  exact (alloc.image state).trace tail

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
