import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupReserve

/-!
  # The public key at the active OP_DUP source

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
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages

variable {flags : Script.Flags} {signature key tail : List UInt8} {address : Word}
  {m : Memory}

/-- The reached source includes the inherited key and both
original payloads, with the entire saved region protected. -/
theorem Dispatched.source (run : Dispatched flags signature key tail ptr address s t)
    (lock : Lock flags signature key (118 :: tail) ptr address m s)
    (prior : Core.SequencePool.Earlier live [(ptr, signature), (address, key)])
    (bound : key.length ≤ 520) :
    Source permissions (withItems reserved [(ptr, signature), (address, key)]) t.mem
      0 sp low 0x6000 0xc0ffee (s.regs 7) (Core.SequencePool.headers 2) address key 2 := by
  have stack := reserved.main prior rfl run.main
  have prog := lock.program
  have env := lock.inputs
  obtain ⟨_, _, _, frame, after, _, _, arg, _⟩ := run.entry
  have guard := (after _ _ (Eval.Numeric.childGap env.copy.depth env.copy.key.2.2.2.1)
    frame.safe).trans (Eval.pending_read _ prog.caller.2.2.1)
  have next : Eval.Payload.Inputs permissions
      (withItems reserved [(ptr, signature), (address, key)]) t.mem s.regs
      (0 + coreAMD64EvalScriptBase) sp low 0x6000 (registers 9) 0xc0ffee data
      (118 :: tail).length :=
    (env.after run.path guard).extend fun _ h => .inl (.inl h)
  have member : (address, key) ∈ [(ptr, signature), (address, key)] := by simp
  have source := stack.storage.2.1.fresh member
  refine ⟨frame.image, frame.exec, next.reserved.image, next.copy, next.release,
    ⟨prog.access, prog.write, next.reserved.frame, next.reserved.away, frame.safe⟩,
    prog.aligned, arg, ?_, stack.storage.2.2, by decide, stack.storage.1.tail.head,
    ⟨stack.storage.2.1.tail.head.1, bound⟩,
    ⟨source.1.2.1, stack.storage.2.1.span member,
      (source.apart (reserved.low env.copy.frame)).flip,
      (source.apart (reserved.low (held (by decide)))).flip⟩⟩
  rw [lock.call.2.2.2.2.2.1, slotEnd _ (by decide)]
  exact stack.header

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
