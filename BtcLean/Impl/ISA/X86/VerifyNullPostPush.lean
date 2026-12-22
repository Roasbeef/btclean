import BtcLean.Impl.ISA.X86.VerifyNullConsumed
import BtcLean.Impl.ISA.X86.VerifyNullSignatureSelect

/-!
  # The x86-64 false push after OP_0 and CHECKSIG

  The empty signature did not take the payload release path.
  The consumer enters the selection block with the vacant slot
  already in RBX, then rejoins the same result publication.

  Checked claims:
  * The checked code clears the vacated slot and publishes one false item.
  * The actual interpreter next reaches the stack limit test.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash key : List UInt8} {flags : Script.Flags} {origin done t : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The available first slot is separate from every caller read. -/
theorem NullSignatureConsumed.apart
    (h : NullSignatureConsumed flags hash key origin done t)
    {a : Word} {k : Nat} (span : Span live a k) :
    DisjointRead (Core.SequencePool.headers 4) 24 a k := by
  simpa using (h.start.resources.2.apart span).storeField 0 24 (by decide)

/-- The checked path reloads the false byte and empties the first slot.
The ordinary CHECKSIG opcode joins the stack limit test. -/
theorem NullSignatureConsumed.push
    (h : NullSignatureConsumed flags hash key origin done t)
    (size : hash.length = 20) :
    ∃ next, CheckedTrace permissions t next ∧ next.pc = coreAMD64EvalScriptBase + 638 ∧
      next.fsBase = 0x6000 ∧ Eval.Live sp (registers 6) next.regs ∧
      next.mem = falseMemory t.mem (Core.SequencePool.headers 4) := by
  have src := h.start.source.after h.reads.1
  have image := (src.inputCode size).1
  have empty := (src.globals size).1.2.1
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have head := (h.reads.2 160 8 (by decide)).trans h.start.control.fields.main
  have bit := (h.reads.2 178 1 (by decide)).trans h.start.result.2
  have op := (h.reads.2 180 4 (by decide)).trans h.start.opcode
  have space : UserSpan permissions.writable (Core.SequencePool.headers 4) 24 := by
    simpa [UserSpan] using h.start.resources.2.2.1.field 0 24 (by decide)
  obtain ⟨_, w, trace, loc, seg, top, bp, script, dst, source, zero, len, cleared⟩ :=
    startNullFalse image h.pc ex h.regs.2.1 h.dst head h.head bit empty
      (readable (by decide)) (readable (by decide)) (readable (by decide)) space
  obtain ⟨_, next, steps, pc, tls, rsp, rbp, kept, mem⟩ :=
    endFalse (Eval.preserve trace image ex) loc ex bp dst source zero len cleared head h.head op
      empty (readable (by decide)) (readable (by decide)) (readable (by decide)) space
      (writable (by decide) (by decide)) (h.apart (held (by decide))) (h.apart (held (by decide)))
      (separate (by decide) (by decide) (by decide)) (h.apart (held (by decide)))
  exact ⟨next, trace.trans steps, pc, tls.trans (seg.trans h.tls),
    ⟨rsp.trans (top.trans h.regs.1), rbp, kept.trans (script.trans h.regs.2.2)⟩, mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
