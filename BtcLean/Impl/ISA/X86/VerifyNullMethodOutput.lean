import BtcLean.Impl.ISA.X86.VerifyNullMethodSpills
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerOutput
import BtcLean.Impl.ISA.X86.EvalCheckerExit

/-!
  # Core publishes the false decision in the caller's Boolean slot

  Checked claims:
  * The method returns zero, then the helper stores a false byte and prepares a successful RET.
  * Both stack entries and the interpreter's return state survive that store.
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

/-- The measured negative return stores zero in the original
result byte and reaches the success epilogue with one in RAX. -/
theorem NullMethodBack.output
    (run : NullMethodBack flags hash key array last out back)
    (b : NullBuiltPush flags hash key array origin start t done last)
    (inv : NullSigInvocation flags hash key origin checked handler start)
    (writes : FindWrites last.mem out.mem)
    (count : readLE out.mem (scriptCode + 28) 4 = word 25)
    (size : hash.length = 20) :
    ∃ u, CheckedTrace permissions back u ∧ u.pc = coreAMD64EvalCheckSigBase + 605 ∧
      u.mem = storeLE 1 back.mem (sp + 178) 0 ∧ u.fsBase = 0x6000 ∧
      u.regs 4 = helperSP ∧ u.regs 0 = 1 := by
  obtain ⟨_, _, _, h⟩ := run.path
  have code := (run.resources b writes).1.checkSigCode size
  have ex : UserSpan permissions.executable coreAMD64EvalCheckSigBase
      coreAMD64EvalCheckSig.size := executable (by decide) (by decide +kernel)
  have mask : back.regs 13 = argument flags :=
    (run.kept 13 (by decide)).trans (b.pushed.returned.mode.2.trans inv.mask)
  have dst := (run.kept 15 (by decide)).trans b.pushed.returned.outputs.2
  have reached := Eval.Consensus.negative (fs := back.fsBase) (f := back.flags) code ex
    h.frame.1 h.result.2 mask dst (writable (by decide) (by decide)) (readable (by decide))
    (separate (by decide) (by decide) (by decide)) h.helper
  rw [← h.result.1] at reached
  obtain ⟨_, z, path, pc, mem, tls, top, one⟩ := reached
  have trace : CheckedTrace permissions back z := path
  have original := run.length count
  have measured : readLE z.mem (helperSP + 76) 4 = word 25 := by
    rw [mem]
    exact ((separate (by decide) (by decide) (by decide) :
      DisjointRead (sp + 178) 1 (helperSP + 76) 4).read_store ..).trans original
  obtain ⟨_, t, steps, next, seg, same, regs⟩ := localCode
    (fs := z.fsBase) (f := z.flags) (Eval.preserve trace code ex) ex top
      (readable (by decide)) measured (by decide)
  rw [← pc] at steps
  exact ⟨t, trace.trans steps, next, same.trans mem, seg.trans (tls.trans h.frame.2.1),
    (congrFun regs 4).trans top, (congrFun regs 0).trans one⟩

/-- The designated Boolean store preserves both callers, the
reader, alternate stack, source and two active input vectors. -/
theorem NullMethodBack.stored
    (run : NullMethodBack flags hash key array last out back)
    (b : NullBuiltPush flags hash key array origin start t done last)
    (writes : FindWrites last.mem out.mem) :
    let heap := storeLE 1 back.mem (sp + 178) 0
    NullSource hash heap true ∧ NullOriginal flags key origin heap ∧
    ItemStack permissions live heap sp array 4 [(0, []), (keySlot, key)] ∧
    readLE heap (sp + 178) 1 = 0 := by
  obtain ⟨src, caller, stack⟩ := run.resources b writes
  obtain ⟨sig, mask, pk, s, lock, earlier⟩ := src
  refine ⟨⟨sig, mask, pk, s, lock, ?_⟩, caller.1.after ?_, stack.after ?_ ?_, ?_⟩
  · intro a n safe
    exact ((safe.1.2.2.1.storeField 178 1 (by decide)).read_store ..).trans
      (earlier a n safe.outer)
  · intro a n safe
    exact (safe.2.2.2.1.storeField 70 1 (by decide)).read_store ..
  · apply stack.header.after
    intro i hi
    exact ((separate (by decide) (by decide) (by decide) :
      DisjointRead (sp + 178) 1 (sp + 1984#64) 24).field i _ hi).read_store ..
  · intro a n away
    exact (away _ _ (held (by decide))).read_store ..
  rw [Btcd.RiscV.readByte]
  simp [storeLE]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
