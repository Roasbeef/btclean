import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupSigRead
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckSig

/-!
  # Dispatch of the fourth non-push opcode under real flags

  The final reader receives the original script byte. The measured
  table entry for opcode 172 selects the CHECKSIG handler. The
  P2SH copy is outside each active payload and the four-slot array.

  Checked claims:
  * The checked path reaches EvalScript +3420 with cursor at the end.
  * The signature, key, checker and original flag word reach the same handler.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

open Core.StackItems (Items)

set_option maxRecDepth 65536

variable {s t v : State} {ptr : Word}

open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {hash signature key : List UInt8} {address : Word}
  {target entry next : State} {items : Items}

variable {checked : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual locking call has read the last byte and dispatched
OP_CHECKSIG with both original operands and both return frames. -/
structure SigDispatched (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address : Word) (s checked target : State) : Prop where
  /-- The counted final token follows the reached comparison loop. -/
  via : ∃ next entry, SigLoop hash (Core.SequencePool.headers 4)
    [(ptr, signature), (address, key)] checked next ∧
    SigAt hash (Core.SequencePool.headers 4) [(ptr, signature), (address, key)] next entry target
  /-- The complete linked interpreter remains loaded. -/
  image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript target.mem
  /-- Both saved frames and input slots name the actual locking call. -/
  caller : Original flags signature key s target.mem
  /-- The original script layout and external images survive. -/
  source : Source hash target.mem
  /-- Version zero, the status pointer and interpreter fields are intact. -/
  fields : SigFields target.mem
  /-- The linked interpreter retains a clear direction flag. -/
  direction : target.directionFlag = false
  /-- The active array and both payloads are separate from the backup. -/
  stack : MainStack permissions reserved target.mem sp (Core.SequencePool.headers 4) 4
    [(ptr, signature), (address, key)]

omit supplied in
/-- Membership in the original two-item prefix separates both
active payloads and the four-slot array from the backup. -/
theorem separatePair {m : Memory} (earlier : Core.SequencePool.Earlier live items)
    (depth : items.length = 2)
    (stack : MainStack permissions live m sp (Core.SequencePool.headers 4) 4 items) :
    MainStack permissions reserved m sp (Core.SequencePool.headers 4) 4 items := by
  refine ⟨stack.nonempty, stack.fits, stack.header, stack.storage.1,
    stack.storage.2.1.extended (reserved.fresh earlier depth), ?_⟩
  rw [reserved, StackItems.withItems_region]
  exact StackItems.extendFresh stack.storage.2.2 (separate (by decide) (by decide) (by decide))

/-- The final byte selects the real signature handler. The reader
and opcode charge preserve the actual checker, flag word, witness pointer
and any P2SH backup made by the caller. -/
theorem Matched.dispatch
    (pass : Matched flags signature key (Core.SequencePool.headers 4) ptr address s v t checked)
    (earlier : Core.SequencePool.Earlier live [(ptr, signature), (address, key)])
    (handler : EqualAt hash (Core.SequencePool.headers 4) items next entry v)
    (size : hash.length = 20) :
    ∃ target, SigDispatched flags hash signature key ptr address s checked target := by
  obtain ⟨next, loop⟩ := pass.advance handler size
  obtain ⟨entry, read, frame⟩ := readCheckSig loop size
  obtain ⟨target, arrived⟩ := (read.preserved loop size).dispatch size
  obtain ⟨trace, keep⟩ := arrived.carry loop
  obtain ⟨_, pop, test⟩ := pass.via
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  exact ⟨target, ⟨next, entry, loop, arrived⟩, Eval.preserve arrived.trace arrived.read.image ex,
    pass.caller.after (frame.trans (LiteralKeeps.charge arrived.mem)),
    keep.source (handler.loaded size pass.reads).1, (pass.fields handler).after keep,
    trace.direction.trans (test.direction.trans pop.direction),
    separatePair earlier rfl arrived.stack⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
