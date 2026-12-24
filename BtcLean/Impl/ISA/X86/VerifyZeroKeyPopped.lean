import BtcLean.Impl.ISA.X86.VerifyZeroKeyPostKey
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerEmpty
import BtcLean.Impl.ISA.X86.VerifyNullConsumed

/-!
  # The empty stack after both operands of a false CHECKSIG

  Both signature cases rejoin here with the physical array empty.
  They differ in the entry point and the saved register.

  Checked claims:
  * One delete call occurs for a nonempty signature and none otherwise.
  * Every loop field, external read and saved frame is intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

open Eval.Payload.Initial (zeroKeyItems)

variable {hash signature : List UInt8} {flags : Script.Flags} {origin done first t : State}
  [supplied : Core.CallerMemory (BitVec 64)]

open Core.StackItems (withRegion)
open StackCopy (DataAllocation)
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

/-- Both operands have been discarded from the four-slot array.
The signature alone decides whether a payload is released. -/
structure ZeroKeyPopped (flags : Script.Flags) (hash signature : List UInt8)
    (origin done t : State) : Prop where
  /-- The helper delivered success and a false result in the original interpreter. -/
  start : ZeroKeyPost flags hash signature origin done
  /-- The null key is skipped, then the signature is released or skipped. -/
  via : ∃ first, NullKeyPop done first ∧
    ((signature = [] ∧ CheckedTrace permissions first t ∧
      t.pc = coreAMD64EvalScriptBase + 13834 ∧ t.regs 3 = Core.SequencePool.headers 4) ∨
    (signature ≠ [] ∧ DataAllocation (withRegion
        (withRegion reserved (Core.SequencePool.headers 4) 96) (reader 20) 20)
        permissions (Core.SequencePool.payload 0) signature.length ∧
      InputRelease first (Core.SequencePool.headers 4) (Core.SequencePool.payload 0)
        (coreAMD64EvalScriptBase + 13830) signature.length 14 t))
  /-- The thread segment remains unchanged. -/
  tls : t.fsBase = 0x6000
  /-- The interpreter frame and locking script registers are intact. -/
  regs : Eval.Live sp (registers 6) t.regs
  /-- The full physical allocation is now empty. -/
  head : Core.Output.Header t.mem (sp + 1984#64) (Core.SequencePool.headers 4)
    (Core.SequencePool.headers 4) (Core.SequencePool.headers 4 + 96)
  /-- The original verifier and locking interpreter frames remain live. -/
  caller : ZeroKeyOriginal flags signature origin t.mem
  /-- Every loop field and all external reads survived both pops. -/
  reads : ComparedReads done.mem t.mem

/-- A successful helper with a false byte leaves EvalScript ready
to push the result into an empty four-slot array. -/
theorem ZeroKeyPost.consume (h : ZeroKeyPost flags hash signature origin done)
    (size : hash.length = 20) :
    ∃ t, ZeroKeyPopped flags hash signature origin done t := by
  obtain ⟨first, one⟩ := h.popKey size
  have caller : ZeroKeyOriginal flags signature origin first.mem :=
    h.caller.after fun _ _ gap => one.readAt (gap.2.2.2.2.1.storeField 8 8 (by decide))
  have head : Core.Output.Header first.mem (sp + 1984#64) (Core.SequencePool.headers 4)
      (Core.SequencePool.headers 4 + 24) (Core.SequencePool.headers 4 + 96) := by
    rw [one.mem]
    exact h.stack.header.setFinish _
  by_cases none : signature = []
  · obtain ⟨t, path, pc, tls, regs, dst, mem⟩ := h.popEmpty size one none
    refine ⟨t, h, ⟨first, one, .inl ⟨none, path, pc, dst⟩⟩, tls, regs, ?_, caller.after ?_, ?_⟩
    · rw [mem]
      exact head.setFinish _
    · intro a k gap
      rw [mem]
      exact (gap.2.2.2.2.1.storeField 8 8 (by decide)).read_store _ _
    rw [mem]
    refine ⟨fun a k safe =>
      ((safe.1.2.2.1.storeField 1992 8 (by decide)).read_store _ _).trans
        (one.reads.1 _ _ safe), ?_⟩
    intro off k fit
    have hi : DisjointRead (sp + 1992#64) 8 sp 1856 :=
      separate (by decide) (by decide) (by decide)
    refine Eq.trans ?_ (one.reads.2 _ _ fit)
    simpa only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
      (hi.field off.toNat k fit).read_store first.mem (Core.SequencePool.headers 4)
  obtain ⟨t, two⟩ := h.popSignature size one none
  refine ⟨t, h, ⟨first, one, .inr ⟨none, h.allocations.1 none, two⟩⟩, two.tls, two.regs,
    two.header head, caller.after fun _ _ gap =>
      two.readAt (gap.2.1.storeField 4096 8 (by decide))
        (gap.2.2.2.2.1.storeField 8 8 (by decide)),
    fun a k safe => (two.reads.1 a k safe).trans (one.reads.1 _ _ safe),
    fun off k fit => (two.reads.2 off k fit).trans (one.reads.2 _ _ fit)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
