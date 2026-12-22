import BtcLean.Impl.ISA.RV64.VerifyKeyHashConstructor
import BtcLean.Impl.ISA.RV64.VerifyVectorText

/-!
  # Canary loads for the vector-backed digest

  Checked claims:
  * The SHA-256 constructor sees the same canary cell and value as the interpreter.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Verify
open VerifyWitness (away)
open Eval.Hash (retained)
open Eval.Payload.Sequence (protectSpan)
open VerifySequenceFixture (kept)

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The interpreter and constructor share the same guard for
any supplied handler entry. -/
theorem BufferAt.vectorCanary {start : State → Prop} {u v : State}
    (buffer : BufferAt sig hash signature key ptr address array fresh t call out start)
    (h : VectorInput hash signature key ptr address array fresh t)
    (ready : Published t out back u array) (ctor : AtCtor u v) :
    readLE v.mem 0xd04a98 8 = 0x6028 ∧ readLE v.mem 0x6028 8 = 0xc0ffee := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space,
    _, _, frame, _⟩ := buffer
  obtain ⟨_, _, _, _, exit, _⟩ := h.frame
  obtain ⟨_, _, _, _, _, mem, _⟩ := ready
  obtain ⟨_, _, _, _, _, _, _, _, _, clear, _⟩ := ctor
  obtain ⟨_, cell, _, _, _, value, _⟩ := exit.check
  rw [clear _ _ (away (by decide)), clear _ _ (away (by decide)), mem]
  exact ⟨(retained space frame (protectSpan (kept (by decide))) (away (by decide))).trans cell,
    (retained space frame (protectSpan (kept (by decide))) (away (by decide))).trans value⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
