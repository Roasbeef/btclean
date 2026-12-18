import BtcLean.Impl.ISA.X86.VerifyUnlockFlagAlternate
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagKey

/-!
  # Both encoding outcomes for a matched key

  The entry at +648 owns the signature and key. The first
  return chooses between a checked error path and the second
  encoding call on that same stack.

  Checked claims:
  * The independent error selects cleanup and success reaches +685 with both vectors.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

/-- A successful encoding check reaches the virtual call setup
with the same signature, public key, flags and saved registers. -/
structure EncodingSuccess (flags : Script.Flags) (signature key : List UInt8)
    (ptr address array : Word) (s t result : State) : Prop where
  /-- The signature and key calls occur on the same checked trace. -/
  path : EncodingReturned flags signature ptr array s t ∧ KeyEncoded flags array t result
  /-- The signature test accepted. -/
  ok : encodingAccepted flags signature = true
  /-- Both checked calls lead from the original helper to the return. -/
  trace : CheckedTrace permissions s result
  /-- Both helpers only write in their own frame. -/
  reads : Scan.Framed s.mem result.mem findSP 192
  /-- All saved registers, including the status and mask, are intact. -/
  kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → result.regs j = s.regs j
  /-- The same two-item stack is available for the next method. -/
  stack : MainStack permissions live result.mem sp array 4 [(ptr, signature), (address, key)]

/-- The original encoding request leads to interpreter cleanup on
the independent DER error, or the second encoding return on success. -/
theorem EncodingInput.checkBoth
    (h : EncodingInput flags signature key array ptr address s)
    (frame : EncodingFrame s.mem) (slot : s.regs 12 = array + 24)
    (script : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem)
    (image : Mapped coreAMD64CheckPubKeyEncodingBase coreAMD64CheckPubKeyEncoding s.mem) :
    ∃ t result,
      (Script.Interpreter.checkSignatureEncoding flags signature = .ok () ∧
        EncodingSuccess flags signature key ptr address array s t result) ∨
      (Script.Interpreter.checkSignatureEncoding flags signature = .error .sigDer ∧
        EncodingFailure flags signature key ptr address array s t result) := by
  obtain ⟨t, run, _⟩ := h.signatureReturn
  cases yes : encodingAccepted flags signature
  · obtain ⟨u, failed⟩ := run.cleanup h frame yes script
    exact ⟨t, u, .inr ⟨by rw [h.agrees, yes]; rfl, failed⟩⟩
  obtain ⟨u, passed⟩ := run.checkKey h yes slot image
  have changes : Scan.Framed s.mem u.mem findSP 192 := by
    intro a n gap
    rw [passed.reads a n gap, run.reads a n gap (by simp [yes])]
  refine ⟨t, u, .inl ⟨by rw [h.agrees, yes]; rfl, ⟨run, passed⟩, yes,
    run.trace.trans passed.trace, changes,
    fun j hj => (passed.kept j hj).trans (run.kept j hj), ?_⟩⟩
  apply h.stack.after
  · apply h.stack.header.after
    intro j hj
    exact changes _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead findSP 192 (sp + 1984#64) 24).field j _ hj)
  intro a n away
  exact changes _ _ (away _ _ (held (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
