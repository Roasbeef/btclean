import BtcLean.Impl.ISA.X86.VerifyUnlockFlagSaves

/-!
  # Consensus encoding success and failure at CHECKSIG +662

  The reached caller owns both stack items and supplies the
  flag word. The result records the real CALL and RET, including
  the nested encoding predicate when DERSIG is active.

  Checked claims:
  * The restored caller gets the independent encoding bit and the DER status on failure.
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

/-- The checked encoding return at CHECKSIG +662 for a nonempty
signature. A failed check also records the concrete Script error. -/
structure EncodingReturned (flags : Script.Flags) (signature : List UInt8) (ptr array : Word)
    (s t : State) : Prop where
  /-- The measured gate and both possible branches lead into the same return. -/
  path : ∃ entry u v, EncodingGate flags signature ptr array s entry u ∧
    EncodingDecision flags signature u v ∧ Returns permissions v (· = t)
  /-- The checked trace begins at the reached caller. -/
  trace : CheckedTrace permissions s t
  /-- The original link supplies the return PC. -/
  pc : t.pc = coreAMD64EvalCheckSigBase + 662
  /-- The stack, thread and direction match the original caller. -/
  frame : t.regs 4 = helperSP ∧ t.fsBase = 0x6000 ∧ t.directionFlag = false
  /-- Every saved register comes from that caller. -/
  kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = s.regs j
  /-- The success bit in EAX matches the independent encoding test. -/
  value : t.regs 0 = if encodingAccepted flags signature then 1 else 0
  /-- Rejection writes the precise four-byte Script error. -/
  error : encodingAccepted flags signature = false → readLE t.mem (registers 9) 4 = 23
  /-- Only the lower helper frame and, for failure, status can change. -/
  reads : ∀ a n, DisjointRead findSP 192 a n →
    (encodingAccepted flags signature = false → DisjointRead (registers 9) 4 a n) →
    readLE t.mem a n = readLE s.mem a n

/-- The complete helper trace returns to +662 with the same Script
outcome for every consensus flag setting and measured signature. -/
theorem EncodingInput.signatureReturn
    (h : EncodingInput flags signature key array ptr address s) :
    ∃ t, EncodingReturned flags signature ptr array s t ∧
      ((t.regs 0 = 1 ∧ Script.Interpreter.checkSignatureEncoding flags signature = .ok ()) ∨
       (t.regs 0 = 0 ∧ readLE t.mem (registers 9) 4 = 23 ∧
         Script.Interpreter.checkSignatureEncoding flags signature = .error .sigDer)) := by
  obtain ⟨entry, u, g⟩ := h.gate
  obtain ⟨v, path⟩ := g.decide h
  obtain ⟨w, t, steps, decoded, ret, pc, mem, tls, top, bit, keep⟩ := path.leave g h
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
  rw [h.agrees, bit]
  cases yes : encodingAccepted flags signature
  · exact .inr ⟨rfl, error yes, rfl⟩
  exact .inl ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
