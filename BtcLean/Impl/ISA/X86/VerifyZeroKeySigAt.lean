import BtcLean.Impl.ISA.X86.VerifyZeroKeySigCarry
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupSigAt

/-!
  # The original caller at the signature handler

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The handler sees both stack slots, the checker and the full original flag word.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

open Core.StackItems (Items)

set_option maxRecDepth 65536

open Eval.Payload.Initial (zeroKeyItems)

variable {s t v : State} {ptr : Word}

open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {hash signature : List UInt8} {address : Word}
  {target entry next : State} {items : Items}

variable {checked : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual locking call has read the last byte and dispatched
OP_CHECKSIG with both original operands and both return frames. -/
structure ZeroKeySigDispatched (flags : Script.Flags) (hash signature : List UInt8)
    (s checked target : State) : Prop where
  /-- The counted final token follows the reached comparison loop. -/
  via : ∃ next entry, ZeroKeySigLoop hash (Core.SequencePool.headers 4)
    (zeroKeyItems signature) checked next ∧
    ZeroKeySigAt hash (Core.SequencePool.headers 4) (zeroKeyItems signature) next entry target
  /-- The complete linked interpreter remains loaded. -/
  image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript target.mem
  /-- Both saved frames and input slots name the actual locking call. -/
  caller : ZeroKeyOriginal flags signature s target.mem
  /-- The original script layout and external images survive. -/
  source : Source hash target.mem
  /-- Version zero, the status pointer and interpreter fields are intact. -/
  fields : SigFields target.mem
  /-- The linked interpreter retains a clear direction flag. -/
  direction : target.directionFlag = false
  /-- The active array and any signature payload are separate from the backup. -/
  stack : ItemStack permissions reserved target.mem sp (Core.SequencePool.headers 4) 4
    (zeroKeyItems signature)

omit supplied in
/-- Membership in the original two-item prefix separates the signature and
the four-slot array from the backup. -/
theorem separateZeroKeyPair {m : Memory} (earlier : Core.SequencePool.Earlier live items)
    (depth : items.length = 2)
    (stack : ItemStack permissions live m sp (Core.SequencePool.headers 4) 4 items) :
    ItemStack permissions reserved m sp (Core.SequencePool.headers 4) 4 items := by
  refine ⟨stack.nonempty, stack.fits, stack.header, stack.storage.1,
    stack.storage.2.1.extended (reserved.fresh earlier depth), ?_⟩
  rw [reserved, StackItems.withItems_region]
  exact StackItems.extendFresh stack.storage.2.2 (separate (by decide) (by decide) (by decide))

/-- The final byte selects the real signature handler. The reader
and opcode charge preserve the actual checker, flag word, witness pointer
and any P2SH backup made by the caller. -/
theorem ZeroKeyMatched.dispatch
    (pass : ZeroKeyMatched flags signature (Core.SequencePool.headers 4) s v t checked)
    (earlier : Core.SequencePool.Earlier live (zeroKeyItems signature))
    (handler : ZeroKeyEqualAt hash (Core.SequencePool.headers 4) items next entry v)
    (size : hash.length = 20) :
    ∃ target, ZeroKeySigDispatched flags hash signature s checked target := by
  obtain ⟨next, loop⟩ := pass.advance handler size
  obtain ⟨entry, read, frame⟩ := readZeroKeyCheckSig loop size
  obtain ⟨target, arrived⟩ := (preservedZeroKeySigRead read loop size).dispatch size
  obtain ⟨trace, keep⟩ := arrived.carry loop
  obtain ⟨_, pop, test⟩ := pass.via
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  exact ⟨target, ⟨next, entry, loop, arrived⟩, Eval.preserve arrived.trace arrived.read.image ex,
    pass.caller.after (frame.trans (LiteralKeeps.charge arrived.mem)),
    SigReads.source keep (handler.loaded size pass.reads).1, (pass.fields handler).after keep,
    trace.direction.trans (test.direction.trans pop.direction),
    separateZeroKeyPair earlier rfl arrived.stack⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
