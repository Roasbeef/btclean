import BtcLean.Impl.ISA.X86.VerifyNullReserve
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupDupRuntime

/-!
  # The x86-64 OP_DUP source above the null signature

  The handler uses the original stack object and its top slot. Its
  allocation and growth helpers must preserve the separate backup
  even though the handler never reads the saved object.

  Checked claims:
  * A reached full stack supplies the key, guard and code for the actual handler.
  * The key's length bound suffices with both stack regions protected.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open Eval.Dup StackItems
open VerifyWitness (low)
open VerifyPairExample (resumed)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages

variable {flags : Script.Flags} {signature key tail : List UInt8} {address : Word}
  {m : Memory}

/-- The reached source includes the inherited key and the
occupied signature header, with the entire saved region protected. -/
theorem NullDispatched.source (run : NullDispatched flags key tail s t)
    (lock : NullLock flags key (118 :: tail) m s)
    (prior : Core.SequencePool.Earlier live [(0, []), (keySlot, key)])
    (pos : 0 < key.length) (bound : key.length ≤ 520) :
    Source permissions (withItems reserved [(0, []), (keySlot, key)]) t.mem
      0 sp low 0x6000 0xc0ffee (s.regs 7) (Core.SequencePool.headers 2) keySlot key 2 := by
  have stack := reserved.withNull prior rfl run.main
  have prog := lock.program
  have env := lock.inputs
  obtain ⟨_, _, _, frame, after, _, _, arg, _⟩ := run.entry
  have guard := (after _ _ (Eval.Numeric.childGap env.copy.depth env.copy.key.2.2.2.1)
    frame.safe).trans (Eval.pending_read _ prog.caller.2.2.1)
  have next : Eval.Payload.Inputs permissions
      (withItems reserved [(0, []), (keySlot, key)]) t.mem s.regs
      (0 + coreAMD64EvalScriptBase) sp low 0x6000 (registers 9) 0xc0ffee data
      (118 :: tail).length :=
    (env.after run.path guard).extend fun _ h => .inl (.inl h)
  have member : (keySlot, key) ∈ [(0, []), (keySlot, key)] := by simp
  have source := stack.storage.2.1.fresh member pos
  refine ⟨frame.image, frame.exec, next.reserved.image, next.copy, next.release,
    ⟨prog.access, prog.write, next.reserved.frame, next.reserved.away, frame.safe⟩,
    prog.aligned, arg, ?_, stack.storage.2.2, by decide, stack.storage.1.tail.head,
    ⟨pos, bound⟩,
    ⟨source.1.2.1, itemSpan stack.storage.2.1 member pos,
      (source.apart (reserved.low env.copy.frame)).flip,
      (source.apart (reserved.low (held (by decide)))).flip⟩⟩
  rw [lock.call.2.2.2.2.2.1, slotEnd _ (by decide)]
  exact stack.header

/-- The copy and growth calls have replies from the same pool and the original header count. -/
theorem NullDispatched.runtime (run : NullDispatched flags key tail s t)
    (prior : Core.SequencePool.Earlier live [(0, []), (keySlot, key)])
    (pos : 0 < key.length) (bound : key.length ≤ 520) :
    Eval.Dup.HandlerRuntime permissions (withItems reserved [(0, []), (keySlot, key)])
      respond 0 move sp low 0x6000 (sp + 1984#64) (Core.SequencePool.headers 2)
      keySlot key.length t 2 := by
  refine ⟨temporary prior rfl pos bound, ?_,
    growth run.supply prior rfl bound, ?_⟩
  · intro _
    exact ⟨run.supply.2, StackItems.prior _ (reserved.low (held (by decide +kernel))),
      StackItems.prior _ (reserved.low (held (by decide))),
      separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide), library _⟩
  rintro _ _ _ _ _ _ _ _ call ⟨_, pc, _⟩
  exact ⟨_, deleteAt pc, resumed _ _ _⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
