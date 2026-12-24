import BtcLean.Impl.ISA.X86.VerifyZeroKeyDupService

/-!
  # The x86-64 OP_DUP source with an empty key on top

  The locking interpreter finds the null key header in the last active
  slot. Its copy needs only the four-slot array.

  Checked claims:
  * The dispatched caller supplies every input of the empty copy.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open StackItems (withItems withRegion)
open Core.SequencePool (Earlier)
open Eval.Payload.Initial (zeroKeyItems)

set_option maxRecDepth 65536

variable {s t : State} {flags : Script.Flags} {signature tail : List UInt8} {m : Memory}

/-- The reached source is the null key header above the original
signature, with the entire saved region protected. -/
theorem ZeroKeyDispatched.source (run : ZeroKeyDispatched flags signature tail s t)
    (lock : ZeroKeyLock flags signature (118 :: tail) m s)
    (prior : Earlier live (zeroKeyItems signature)) :
    Eval.Dup.EmptySource permissions (withItems reserved (zeroKeyItems signature)) t.mem
      0 sp low 0x6000 0xc0ffee (s.regs 7) (Core.SequencePool.headers 2) 2 := by
  have stack := reserved.withNull prior rfl run.main
  have prog := lock.program
  have env := lock.inputs
  obtain ⟨_, _, _, frame, after, _, _, arg, _⟩ := run.entry
  have guard := (after _ _ (Eval.Numeric.childGap env.copy.depth env.copy.key.2.2.2.1)
    frame.safe).trans (Eval.pending_read _ prog.caller.2.2.1)
  have next : Eval.Payload.Inputs permissions
      (withItems reserved (zeroKeyItems signature)) t.mem s.regs
      (0 + coreAMD64EvalScriptBase) sp low 0x6000 (registers 9) 0xc0ffee data
      (118 :: tail).length :=
    (env.after run.path guard).extend fun _ h => .inl (.inl h)
  refine ⟨frame.image, frame.exec, next.reserved.image, next.copy, next.release,
    ⟨prog.access, prog.write, next.reserved.frame, next.reserved.away, frame.safe⟩,
    prog.aligned, arg, ?_, stack.storage.2.2, by decide, stack.storage.1.tail.head.1⟩
  rw [lock.call.2.2.2.2.2.1, Eval.Dup.slotEnd _ (by decide)]
  exact stack.header

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
