import BtcLean.Impl.ISA.X86.VerifyNullMethodControl

/-!
  # The x86-64 helper returns to EvalScript after a false signature

  Checked claims:
  * The continuation from the deletion return reaches the actual EvalScript caller.
  * The success register and false decision byte accompany the original slots and reader.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (headers reader signatureBuffer)
open Core.StackItems (Items)
open Eval.Checker
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin start t done last target before checked entry out final first
    s u v w z sigEntry signed keyEntry middle result back
    prev ip handler loop earlier returned : State}
  {items : Items}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- A complete EvalCheckSig return follows the actual deletion
call and checker, preserves all enclosing reads except the named
scratch and outputs, and restores the caller's six registers. -/
structure NullHelperReturn (handler start out returned : State) : Prop where
  /-- The checked instructions from offset 552 end in the helper's RET. -/
  run : Returns permissions out (· = returned)
  /-- The helper preserves the live interpreter fields. -/
  reads : CheckerReads handler.mem returned.mem
  /-- The callee-saved registers equal those at the original helper entry. -/
  kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → returned.regs j = start.regs j

/-- The checker result is false, but the helper's return register
signals successful execution. The original interpreter sees both
facts, the same slots and an exhausted cursor at offset 13704. -/
theorem NullBuiltPush.post
    (b : NullBuiltPush flags hash key (Core.SequencePool.headers 4) origin start t done last)
    (inv : NullSigInvocation flags hash key origin checked handler start)
    (pass : NullMatched flags key (Core.SequencePool.headers 4) origin target prev checked)
    (eq : NullEqualAt hash (Core.SequencePool.headers 4) items loop earlier target)
    (writes : FindWrites last.mem out.mem)
    (count : readLE out.mem (scriptCode + 28) 4 = word 25)
    (result : FindReturned last.regs (Script.payToPubKeyHashScript hash) 0 final out)
    (size : hash.length = 20) (pos : 0 < key.length) (limit : key.length ≤ 520) :
    ∃ returned, NullHelperReturn handler start out returned ∧
      NullPost flags hash key origin returned := by
  obtain ⟨back, run⟩ := b.checkEmpty inv writes result size pos limit
  obtain ⟨saved, guard, link, reads⟩ := run.spills b inv writes
  obtain ⟨_, _, _, reject⟩ := run.path
  obtain ⟨t, trace, pc, mem, tls, top, one⟩ := run.output b inv writes count size
  obtain ⟨restored, same, pushed⟩ := checkerOutputSaved saved guard link false
  simp only [Bool.false_eq_true, ↓reduceIte] at restored same pushed
  obtain ⟨code, outer, stored, zero⟩ := run.stored b writes
  rw [← mem] at restored same pushed code outer stored zero
  have ex : UserSpan permissions.executable coreAMD64EvalCheckSigBase
      coreAMD64EvalCheckSig.size := executable (by decide) (by decide +kernel)
  obtain ⟨before, done, steps, decoded, ret, next, keep, seg, rsp, ax, bx, bp, a, b, c, d, _⟩ :=
    Eval.Checker.leave (f := t.flags) (fs := t.fsBase) (code.checkSigCode size) ex top
      (readable (by decide)) (by rw [tls]; exact readable (by decide))
      (by rw [tls]; exact same) (by rw [pushed]; decide)
  rw [← pc] at steps
  have suffixPath : CheckedTrace permissions t done := steps.tail ret
  have kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → done.regs j = start.regs j := by
    obtain ⟨r3, r5, r12, r13, r14, r15⟩ := restored
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bx.trans r3
    · exact bp.trans r5
    · exact a.trans r12
    · exact b.trans r13
    · exact c.trans r14
    · exact d.trans r15
  have after : CheckerReads handler.mem done.mem := by
    rw [keep, mem]
    exact fun a k gap buf endPtr slot => (slot.read_store ..).trans (reads a k gap buf endPtr slot)
  obtain ⟨control, opcode⟩ := inv.start.control pass eq after
  refine ⟨done, ⟨⟨before, done, run.trace.trans (trace.trans steps), decoded, ret, rfl⟩,
    after, kept⟩, next.trans pushed, ⟨ax.trans one, by rw [keep]; exact zero⟩,
    ⟨rsp, seg.trans tls, suffixPath.direction.trans (trace.direction.trans reject.frame.2.2),
      (kept 5 (by decide)).trans inv.frame.1, (kept 12 (by decide)).trans inv.frame.2⟩,
    ?_, ?_, keep.symm ▸ outer, keep.symm ▸ code, control, opcode⟩
  · rw [keep]
    exact stored.header
  rw [keep]
  exact stored.storage

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
