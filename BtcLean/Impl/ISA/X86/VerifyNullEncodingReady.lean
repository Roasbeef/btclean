import BtcLean.Impl.ISA.X86.VerifyNullHelperImage
import BtcLean.Impl.ISA.X86.VerifyUnlockFindReturn
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagKey

/-!
  # The x86-64 empty signature reaches the encoding checks

  Checked claims:
  * Both count tests preserve the caller's two actual operands.
  * The flag register contains the original consensus flags.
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

/-- The inline temporary is dead. Both vector slots and the original
flags remain available for the encoding checks. -/
structure NullEncodingReady (flags : Script.Flags) (hash key : List UInt8)
    (array : Word) (last out first : State) : Prop where
  /-- The two checked branches did not call free. -/
  trace : CheckedTrace permissions out first
  /-- EvalCheckSig is about to call the signature checker. -/
  pc : first.pc = coreAMD64EvalCheckSigBase + 648
  /-- The count tests left the caller's memory unchanged. -/
  mem : first.mem = out.mem
  /-- The checked epilogue restored the caller's stack and thread. -/
  frame : first.regs 4 = helperSP ∧ first.fsBase = 0x6000 ∧ first.directionFlag = false
  /-- The six callee-saved registers survived the helper. -/
  saved : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → first.regs j = last.regs j
  /-- The slots, consensus word and status pointer refer to this invocation. -/
  args : first.regs 5 = array ∧ first.regs 12 = array + 24 ∧
    first.regs 13 = argument flags ∧ first.regs 14 = registers 9
  /-- The external reads still come from the original caller. -/
  source : NullSource hash first.mem
  /-- The stack retains the null slot followed by the allocated key. -/
  stack : ItemStack permissions live first.mem sp array 4 [(0, []), (keySlot, key)]

/-- A one-byte temporary and the returned zero count skip deallocation
and the script-code error. The same two operands reach the encoding call. -/
theorem NullBuiltPush.encodingReady
    (b : NullBuiltPush flags hash key array origin start t done last)
    (inv : NullSigInvocation flags hash key origin checked entry start)
    (writes : FindWrites last.mem out.mem)
    (result : FindReturned last.regs (Script.payToPubKeyHashScript hash) 0 final out)
    (size : hash.length = 20) :
    ∃ first, NullEncodingReady flags hash key array last out first := by
  have src := b.pushed.source.after (heap := out.mem) fun a n safe =>
    writes a n (safe.2.storeField 3592 288 (by decide)) (safe.2.storeField 3928 32 (by decide))
  have ex := executable (a := coreAMD64EvalCheckSigBase) (n := coreAMD64EvalCheckSig.size)
    (by decide) (by decide +kernel)
  have temp : readLE out.mem (helperSP + 108) 4 = word 1 := by
    rw [writes _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))]
    exact b.pushLength
  obtain ⟨_, z, steps, pc, tls, mem, kept⟩ :=
    Eval.Encoding.temporary (f := out.flags) (fs := out.fsBase)
      (src.checkSigCode size) ex result.frame.1 temp (readable (by decide)) (by decide)
  rw [← result.pc] at steps
  have trace : CheckedTrace permissions out z := steps
  have r := b.pushed.returned
  have mask : last.regs 13 = argument flags := r.mode.2.trans inv.mask
  obtain ⟨_, first, next, stop, thread, memory, regs⟩ :=
    Eval.Consensus.deletionCount (r := z.regs) (flags := flags) (n := 0) (f := z.flags)
      (fs := z.fsBase)
      (Eval.preserve trace (src.checkSigCode size) ex) ex
      (by rw [kept]; exact result.count) (by decide)
      (by rw [kept]; exact (result.kept 13 (by decide)).trans mask)
  change z.pc = coreAMD64EvalCheckSigBase + 563 at pc
  rw [← pc] at next
  have path : CheckedTrace permissions out first := trace.trans next
  have same := memory.trans mem
  have save : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → first.regs j = last.regs j := by
    rw [regs, kept]
    exact result.kept
  refine ⟨first, path, stop, same, ⟨by rw [regs, kept]; exact result.frame.1,
    thread.trans (tls.trans result.frame.2.1), path.direction.trans result.frame.2.2⟩, save,
    ⟨(save 5 (by decide)).trans r.vectors.1, (save 12 (by decide)).trans r.vectors.2,
      (save 13 (by decide)).trans mask, (save 14 (by decide)).trans r.outputs.1⟩,
    by rw [same]; exact src, ?_⟩
  rw [same]
  have changes : Scan.Framed last.mem out.mem findScratch 368 :=
    fun a n gap => writes _ _ (gap.storeField 0 288 (by decide))
      (gap.storeField 336 32 (by decide))
  apply b.pushed.stack.after
  · apply b.pushed.stack.header.after
    intro i hi
    exact changes _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead findScratch 368 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact changes _ _ (away _ _ (held (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
