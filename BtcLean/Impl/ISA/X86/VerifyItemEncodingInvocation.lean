import BtcLean.Impl.ISA.X86.VerifyItemEncodingInput
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagInvocation

/-!
  # The CHECKSIG encoding call and saved arguments with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The checked CALL and prologue preserve the measured vector, status address and flags.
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

/-- The +648 call passes the flag word, first slot and status to the
signature helper and installs the measured +662 continuation. -/
theorem ItemEncodingInput.invoke (h : ItemEncodingInput flags signature key array ptr address s) :
    ∃ t, EncodingInvocation flags coreAMD64CheckSignatureEncodingBase
      (coreAMD64EvalCheckSigBase + 662) array s t ∧ t.regs 2 = registers 9 := by
  obtain ⟨_, t, run, target, tls, mem, rsp, slot, mask, status, saved⟩ :=
    Eval.Consensus.signatureCall (fs := s.fsBase) (f := s.flags) h.check
      (executable (by decide) (by decide +kernel)) h.frame.1
      (writable (by decide) (by decide)) h.mask
  rw [← h.pc] at run
  have trace : CheckedTrace permissions s t := run
  exact ⟨t, ⟨trace, target, mem, ⟨rsp, tls.trans h.frame.2.1,
    trace.direction.trans h.frame.2.2⟩, ⟨slot.trans h.sig, mask⟩, saved⟩,
    status.trans h.status⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
