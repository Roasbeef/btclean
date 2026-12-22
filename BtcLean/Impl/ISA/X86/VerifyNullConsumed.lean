import BtcLean.Impl.ISA.X86.VerifyNullPostKey

/-!
  # Consuming both CHECKSIG operands after OP_0

  The main stack has no occupied items after the second pop.
  The key required a release and link. The null signature required
  only the occupied-end store.

  Checked claims:
  * Both pops retain the caller frames, result byte and interpreter locals.
  * They leave the original four-slot allocation empty.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (DisjointRead storeLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Core.SequencePool (reader)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash key : List UInt8} {flags : Script.Flags} {origin done t : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The key release and checked null branch reach +13834 with no
occupied slots and with both callers intact. -/
structure NullSignatureConsumed (flags : Script.Flags) (hash key : List UInt8)
    (origin done t : State) : Prop where
  /-- The helper delivered success and a false result in the original interpreter. -/
  start : NullPost flags hash key origin done
  /-- The reader, main array and optional backup are all separate from the key. -/
  allocated : StackCopy.DataAllocation (Core.StackItems.withRegion
      (Core.StackItems.withRegion reserved (Core.SequencePool.headers 4) 96) (reader 20) 20)
    permissions keySlot key.length
  /-- The only release is for the key, followed by the checked null jump. -/
  via : ∃ first, InputRelease done (Core.SequencePool.headers 4 + 24) keySlot
      (coreAMD64EvalScriptBase + 13778) key.length 3 first ∧ CheckedTrace permissions first t ∧
    t.mem = storeLE 8 first.mem (sp + 1992#64) (Core.SequencePool.headers 4)
  /-- The null jump skips the reload of the array end. -/
  pc : t.pc = coreAMD64EvalScriptBase + 13834
  /-- The thread segment remains unchanged. -/
  tls : t.fsBase = 0x6000
  /-- The interpreter frame and locking script registers are intact. -/
  regs : Eval.Live sp (registers 6) t.regs
  /-- RBX already points to the beginning of the array. -/
  dst : t.regs 3 = Core.SequencePool.headers 4
  /-- The full physical allocation is now empty. -/
  head : Core.Output.Header t.mem (sp + 1984#64) (Core.SequencePool.headers 4)
    (Core.SequencePool.headers 4) (Core.SequencePool.headers 4 + 96)
  /-- The original verifier and locking interpreter frames remain live. -/
  caller : NullOriginal flags key origin t.mem
  /-- Every loop field and all external reads survived both pops. -/
  reads : ComparedReads done.mem t.mem

/-- A successful helper with a false byte leaves EvalScript ready
to push the result into an empty four-slot array. -/
theorem NullPost.consume (h : NullPost flags hash key origin done)
    (size : hash.length = 20) :
    ∃ t, NullSignatureConsumed flags hash key origin done t := by
  obtain ⟨first, one⟩ := h.popKey size
  obtain ⟨t, path, pc, tls, regs, dst, mem⟩ := h.popSignature size one
  refine ⟨t, h, h.allocations.1, ⟨first, one, path, mem⟩, pc, tls, regs, dst,
    ?_, h.caller.after ?_, ?_⟩
  · rw [mem]
    exact (one.header h.head).setFinish _
  · intro a k gap
    have hi := gap.2.2.2.2.1.storeField 8 8 (by decide)
    rw [mem]
    exact (hi.read_store _ _).trans
      (one.readAt (gap.2.1.storeField 4096 8 (by decide)) hi)
  rw [mem]
  refine ⟨fun a k safe =>
    ((safe.1.2.2.1.storeField 1992 8 (by decide)).read_store _ _).trans
      (one.reads.1 _ _ safe), ?_⟩
  intro off k fit
  have hi : DisjointRead (sp + 1992#64) 8 sp 1856 := separate (by decide) (by decide) (by decide)
  refine Eq.trans ?_ (one.reads.2 _ _ fit)
  simpa only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    (hi.field off.toNat k fit).read_store first.mem (Core.SequencePool.headers 4)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
