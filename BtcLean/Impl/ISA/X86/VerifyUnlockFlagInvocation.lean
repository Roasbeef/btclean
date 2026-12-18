import BtcLean.Impl.ISA.X86.VerifyUnlockFlagEncoding

/-!
  # The CHECKSIG encoding call and saved arguments

  The same link and original vector slots remain outside all
  six register saves. The status argument is the original RDX.

  Checked claims:
  * The checked CALL and prologue preserve the measured vector, status address and flags.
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

/-- The encoding CALL with a live flag word and saved registers. -/
structure EncodingInvocation (flags : Script.Flags) (pc link slot : Word)
    (s t : State) : Prop where
  /-- The real checked call enters the helper. -/
  trace : CheckedTrace permissions s t
  /-- The callee address matches the linked target. -/
  entry : t.pc = pc
  /-- The only write pushes the actual return word. -/
  mem : t.mem = storeLE 8 s.mem (helperSP - 8) link
  /-- The callee retains the stack, TLS and direction. -/
  frame : t.regs 4 = helperSP - 8 ∧ t.fsBase = 0x6000 ∧ t.directionFlag = false
  /-- RDI and RSI supply the slot and the caller's flags. -/
  args : t.regs 7 = slot ∧ t.regs 6 = argument flags
  /-- The call leaves six registers unchanged. -/
  saved : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = s.regs j

/-- The +648 call passes the flag word, first slot and status to the
signature helper and installs the measured +662 continuation. -/
theorem EncodingInput.invoke (h : EncodingInput flags signature key array ptr address s) :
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

/-- The six pushes preserve all reads outside the link and helper frame. -/
theorem EncodingInvocation.saves (call : EncodingInvocation flags pc link slot s t) :
    Scan.Framed s.mem (Eval.CheckSig.prologue t.mem findSP t.regs) findSP 192 := by
  intro a n gap
  have save : DisjointRead findSP 184 a n := fun i hi => le_trans (by decide) (gap i hi)
  rw [Eval.CheckSig.saveFrame _ _ _ _ _ save, call.mem]
  exact (gap.storeField 184 8 (by decide)).read_store _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
