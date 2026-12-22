import BtcLean.Impl.ISA.X86.VerifyNullEncodingEmpty
import BtcLean.Impl.ISA.X86.VerifyNullEncodingReady

/-!
  # Core skips the DER predicate on the null signature

  Checked claims:
  * The signature encoding call passes the caller's flag word and the null slot.
  * Its two equal pointers reach the success epilogue without a payload read.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin start t done last target before checked entry out final first
    s u v w z sigEntry signed keyEntry middle result : State}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The signature CALL passes the real flags and the first slot even
though the slot has two zero bounds. -/
theorem NullEncodingReady.invoke
    (h : NullEncodingReady flags hash key array last out s) (size : hash.length = 20) :
    ∃ t, EncodingInvocation flags coreAMD64CheckSignatureEncodingBase
      (coreAMD64EvalCheckSigBase + 662) array s t ∧ t.regs 2 = registers 9 := by
  obtain ⟨_, t, run, target, tls, mem, rsp, slot, mask, status, saved⟩ :=
    Eval.Consensus.signatureCall (fs := s.fsBase) (f := s.flags)
      (h.source.checkSigCode size)
      (executable (by decide) (by decide +kernel)) h.frame.1
      (writable (by decide) (by decide)) h.args.2.2.1
  rw [← h.pc] at run
  have trace : CheckedTrace permissions s t := run
  exact ⟨t, ⟨trace, target, mem, ⟨rsp, tls.trans h.frame.2.1,
    trace.direction.trans h.frame.2.2⟩, ⟨slot.trans h.args.1, mask⟩, saved⟩,
    status.trans h.args.2.2.2⟩

/-- The measured bounds agree, so the checked signature routine takes
the success branch with either setting of DERSIG. -/
theorem NullEncodingReady.gate
    (h : NullEncodingReady flags hash key array last out s) (size : hash.length = 20) :
    ∃ entry t, EncodingInvocation flags coreAMD64CheckSignatureEncodingBase
        (coreAMD64EvalCheckSigBase + 662) array s entry ∧ entry.regs 2 = registers 9 ∧
      CheckedTrace permissions entry t ∧ t.pc = coreAMD64CheckSignatureEncodingBase + 106 ∧
      t.mem = signatureSaves s entry ∧ t.regs 4 = findSP + 96 ∧ t.fsBase = 0x6000 := by
  obtain ⟨entry, call, status⟩ := h.invoke size
  have ex := executable (a := coreAMD64CheckSignatureEncodingBase)
    (n := coreAMD64CheckSignatureEncoding.size) (by decide) (by decide +kernel)
  obtain ⟨_, z, saved, pc, tls, mem, top, arg, mask, err⟩ :=
    Eval.Encoding.signatureSaveStatus (sp := findSP) (fs := entry.fsBase) (f := entry.flags)
      (Eval.preserve call.trace (h.source.encoding size).1 ex) ex call.frame.1
      (writable (by decide) (by decide))
  rw [VectorFrame.addZero, ← call.entry] at saved
  have trace : CheckedTrace permissions entry z := saved
  have seg := tls.trans call.frame.2.1
  have reads : Scan.Framed s.mem z.mem findSP 192 := mem.symm ▸ call.saves
  have gap : DisjointRead findSP 192 array 96 := h.stack.apart (held (by decide))
  have slot : Core.Output.Holds s.mem array 0 0 [] := by
    simpa [word] using h.stack.storage.1 0 (by simp)
  have same : readLE z.mem array 8 = readLE z.mem (array + 8) 8 := by
    rw [reads array 8 (by simpa using gap.field 0 8 (by decide)),
      reads (array + 8) 8 (gap.field 8 8 (by decide)), slot.1.1, slot.1.2.1]
    decide
  have access : UserSpan permissions.readable array 96 := h.stack.storage.2.2.1.2.1
  obtain ⟨_, t, path, next, fs, updated, rsp⟩ :=
    Eval.Consensus.emptySignatureFlags (f := z.flags) (fs := z.fsBase)
      (Eval.preserve (call.trace.trans trace) (h.source.encoding size).1 ex) ex top
      (arg.trans call.args.1) (by simpa using access.field 0 16 (by decide)) same
      (by rw [seg]; exact readable (by decide)) (writable (by decide) (by decide))
  rw [← pc] at path
  refine ⟨entry, t, call, status, trace.trans path, next, ?_, rsp, fs.trans seg⟩
  rw [updated, seg, reads _ _ (separate (by decide) (by decide) (by decide)), mem,
    signatureSaves]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
