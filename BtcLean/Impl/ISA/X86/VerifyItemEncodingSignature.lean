import BtcLean.Impl.ISA.X86.VerifyItemEncodingSaves
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagSignature

/-!
  # Consensus encoding success and failure at CHECKSIG +662 with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The restored caller gets the independent encoding bit and the DER status on failure.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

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

/-- The complete helper trace returns to +662 with the same Script
outcome for every consensus flag setting and measured signature. -/
theorem ItemEncodingInput.signatureReturn
    (h : ItemEncodingInput flags signature key array ptr address s) (nonempty : signature ≠ []) :
    ∃ t, EncodingReturned flags signature ptr array s t ∧
      ((t.regs 0 = 1 ∧ Script.Interpreter.checkSignatureEncoding flags signature = .ok ()) ∨
       (t.regs 0 = 0 ∧ readLE t.mem (registers 9) 4 = 23 ∧
         Script.Interpreter.checkSignatureEncoding flags signature = .error .sigDer)) := by
  obtain ⟨entry, u, g⟩ := h.gate nonempty
  obtain ⟨v, path⟩ := EncodingGate.itemDecide g h nonempty
  obtain ⟨w, t, steps, decoded, ret, pc, mem, tls, top, bit, keep⟩ := EncodingDecision.itemLeave
      path g h
  have run : CheckedTrace permissions s t :=
    (g.call.trace.trans g.trace).trans (path.trace.trans (steps.tail ret))
  have error : encodingAccepted flags signature = false → readLE t.mem (registers 9) 4 = 23 :=
    fun fail => mem.symm ▸ (path.error fail).2
  refine ⟨t, ⟨⟨entry, u, v, g, path, w, t, steps, decoded, ret, rfl⟩, run, pc,
    ⟨top, tls, run.direction.trans h.frame.2.2⟩, keep, bit, error, ?_⟩, ?_⟩
  · have high : Scan.Framed s.mem u.mem findSP 192 := by
      rw [g.mem, signatureSaves]
      exact Scan.Framed.write (by decide) g.call.saves
    intro a n gap status
    have low : DisjointRead findSP 96 a n := fun i hi => le_trans (by decide) (gap i hi)
    rw [mem, path.reads a n low status, high a n gap]
  rw [encodingVerdict nonempty, bit]
  cases yes : encodingAccepted flags signature
  · exact .inr ⟨rfl, error yes, rfl⟩
  exact .inl ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
