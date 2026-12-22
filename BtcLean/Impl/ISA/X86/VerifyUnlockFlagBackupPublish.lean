import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupPublishFrame

/-!
  # Publishing HASH160 and returning to the flagged opcode loop

  The retired key allocation is replaced with a 20-byte allocation
  at the same address. The caller publishes the digest, deletes the
  temporary and checks the combined main and alternate stack size.

  Checked claims:
  * The checked execution reaches +723 with signature, key and HASH160 of the key.
  * The exact original interpreter controls, flag spill and both stacks survive.
  * The locking suffix is still the committed hash push and the final two checks.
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

open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {hash signature key : List UInt8} {address : Word}
  {call result : State}

/-- The checked digest publication retains the original locking
call's controls as well as the completed three-item hash stack. -/
structure Published (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address : Word) (s call result ended : State) : Prop
    extends HashComplete hash signature key ptr address (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result ended where
  /-- Reads outside the publication stores agree with the hash return. -/
  frame : PublishedFrame result.mem ended.mem
  /-- The two original payloads occupy slots before the digest payload. -/
  earlier : Core.SequencePool.Earlier live [(ptr, signature), (address, key)]
  /-- The live registers still correspond to the precise caller. -/
  regs : Eval.Live sp (s.regs 6) ended.regs
  /-- The two charges and locking cursor retain the original register file. -/
  original : Control s.regs (readLE call.mem (sp + 108#64) 4) ended.mem
  /-- The checker, record, script and all flags still identify the caller. -/
  inputs : Eval.InputSlots ended.mem sp data (s.regs 1) s.regs
  /-- The original flag projection remains unchanged at the loop boundary. -/
  flagsWord : (readLE ended.mem (sp + 104#64) 4).truncate 32 = Spend.coreFlagWord flags
  /-- The saved P2SH stack still consists of both original items when enabled. -/
  saved : SavedCopy flags signature key ended.mem

/-- Publication replaces only the key copy with its digest,
then executes the checked depth comparison at the end of OP_HASH160. -/
theorem Digested.publish (h : Digested flags hash signature key ptr address s call result)
    (size : hash.length = 20) (bound : key.length ≤ 520) :
    ∃ ended, Published flags hash signature key ptr address s call result ended := by
  obtain ⟨returned, base⟩ := h.removed size bound
  obtain ⟨request, alloc, reserve⟩ := base.allocate
  obtain ⟨stub, transfer⟩ := reserve.transfer base
  obtain ⟨copied, done, same⟩ := moveDigest transfer base reserve
  have ready := done.prepared base reserve transfer size
  obtain ⟨released, after, del⟩ := done.release base.release ready
  obtain ⟨ended, checked⟩ := del.depth ready
  have frame := publishedFrame base.release reserve transfer same del checked
  have script : copied.regs 12 = s.regs 6 := by
    rw [done.abi.2.2.2.1 12 (by decide), transfer.saved.2.1, reserve.saved.2.2.1,
      base.release.saved.2.2.1, h.script]
  have regs : Eval.Live sp (s.regs 6) ended.regs := by
    rw [← script, ← del.regs.1.2.2]
    exact checked.2.2.2.2
  have ctrl := h.control.after base.release.retained base.release.image
  have current := ctrl.after ((done.kept reserve transfer).retained base.release.slots) done.code
  have kept := current.after (del.retained ready.stack) del.image
  have inputs := frame.inputs h.inputs
  rw [← checked.2.2.1] at kept
  refine ⟨ended, ⟨⟨copied, released, after, ?_, del, checked⟩, checked.2.1,
    ⟨s.regs, checked.2.2.2.1, regs, kept⟩, ?_, ?_, ?_⟩, frame, h.earlier, regs, kept, inputs,
    inputs.2.2.2.trans (h.inputs.2.2.2.symm.trans h.flagsWord), frame.saved h.saved⟩
  · exact ⟨returned, request, alloc, stub, base, reserve, transfer, done⟩
  · rw [checked.2.2.1]
    exact del.stack done base.release reserve ready.stack
  · rw [checked.2.2.1]
    exact del.remaining ready size
  rw [checked.2.2.1]
  exact del.supply

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
