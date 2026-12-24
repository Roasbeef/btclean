import BtcLean.Impl.ISA.X86.VerifyNullPost
import BtcLean.Impl.ISA.X86.VerifyNullSignaturePop

/-!
  # The x86-64 key release and null-signature jump

  The helper returned successfully with both input slots occupied.
  The key still has its original capacity. The next slot has a null
  address, so the loop skips that delete and its return-site reload.

  Checked claims:
  * The first release uses the actual key slot and length.
  * The second pop reaches EvalScript +13834 with the empty stack end in RBX.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Core.SequencePool (reader)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash key : List UInt8} {flags : Script.Flags} {origin done first : State}
  [supplied : Core.CallerMemory (BitVec 64)]

open Core.StackItems (withRegion)
open StackCopy (DataAllocation)

/-- The key remains a real allocation separate from the caller and
the physical four-slot array. -/
theorem NullPost.resources (h : NullPost flags hash key origin done) :
    DataAllocation (withRegion live (Core.SequencePool.headers 4) 96) permissions
      keySlot key.length ∧
    DataAllocation live permissions (Core.SequencePool.headers 4) 96 := by
  obtain ⟨_, owned, slots⟩ := h.pair
  have pos : 0 < key.length := by
    cases key with
    | nil => exact ((show keySlot ≠ 0 by decide) (owned.null _ (by simp))).elim
    | cons => simp
  exact ⟨(owned.extended slots).tail.fresh (by simp) pos,
    Core.StackItems.restrictFresh slots fun _ x => .inl x⟩

/-- At the key release, the physical array, reader and backup do
not overlap the key. The reader remains separate from all of them. -/
theorem NullPost.allocations (h : NullPost flags hash key origin done) :
    DataAllocation (withRegion (withRegion reserved (Core.SequencePool.headers 4) 96)
        (reader 20) 20) permissions keySlot key.length ∧
    DataAllocation (withRegion reserved (Core.SequencePool.headers 4) 96)
      permissions (reader 20) 20 := by
  have keyGap := h.resources.1.apart
    (Core.StackItems.regionSpan live
      (by decide : (Core.SequencePool.headers 4).toNat + 96 ≤ 2 ^ 64))
  have bound : key.length ≤ (Core.SequencePool.headers 4 - keySlot).toNat := by
    simpa using keyGap 0 (by decide)
  have fit : keySlot.toNat + key.length ≤ 2 ^ 64 := h.resources.1.2.2.2.1.le
  have before : keySlot.toNat + key.length ≤ (Core.SequencePool.headers 4).toNat := by
    exact (Nat.add_le_add_left bound _).trans (by decide)
  have backup : DisjointRead vector 4096 keySlot key.length :=
    separate (by decide) fit (.inr (before.trans (by decide)))
  have stream : DisjointRead (reader 20) 20 keySlot key.length :=
    separate (by decide) fit (.inr (before.trans (by decide)))
  have fresh := Core.SequencePool.reader_fresh (cap := 0) (n := 20) (live := live)
    access (fun _ low => lt_trans low (by decide)) (by decide) (by decide) (by decide)
  have data := Core.StackItems.extendFresh (Core.StackItems.extendFresh h.resources.1 backup) stream
  refine ⟨Core.StackItems.restrictFresh data ?_, ?_⟩
  · intro a x
    rcases x with ((old | saved) | hdr) | buf
    · exact .inl (.inl (.inl old))
    · exact .inl (.inr saved)
    · exact .inl (.inl (.inr hdr))
    · exact .inr buf
  exact Core.StackItems.extendFresh
    (Core.StackItems.extendFresh fresh (separate (by decide) (by decide) (by decide)))
    (separate (by decide) (by decide) (by decide))

/-- A successful helper result reaches the key's sized delete,
then resumes at the original +13778 link. -/
theorem NullPost.popKey (h : NullPost flags hash key origin done)
    (size : hash.length = 20) :
    ∃ first, InputRelease done (Core.SequencePool.headers 4 + 24) keySlot
      (coreAMD64EvalScriptBase + 13778) key.length 3 first := by
  obtain ⟨image, del⟩ := h.source.inputCode size
  obtain ⟨top, tls, df, bp, script⟩ := h.frame
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have text := region_mapped image 13704 74
  have fetch := region_span ex (by decide +kernel : 13704 + 74 ≤ coreAMD64EvalScript.size)
  rw [← key_eq] at text fetch
  have run := Eval.Checker.popKey (f := done.flags) (fs := done.fsBase) text fetch rfl
    top bp (by rw [h.result.1]; rfl) h.control.fields.main h.head h.pair.1.tail.head.1
    h.allocations.1.1.1
    (readable (by decide)) (readable (by decide)) (writable (by decide) (by decide))
    h.resources.2.1.2.1 (h.resources.2.apart (held (by decide))).flip
    (writable (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 13704#64 + 0 = done.pc from h.pc.symm] at run
  obtain ⟨_, _, path, edge⟩ := run
  exact releaseInput path edge (by decide) (by decide) df script tls del

/-- The shortened stack's first slot is null. EvalScript consumes it
without a second release and reaches the result-byte selection. -/
theorem NullPost.popSignature (h : NullPost flags hash key origin done)
    (size : hash.length = 20)
    (one : InputRelease done (Core.SequencePool.headers 4 + 24) keySlot
      (coreAMD64EvalScriptBase + 13778) key.length 3 first) :
    ∃ t, CheckedTrace permissions first t ∧ t.pc = coreAMD64EvalScriptBase + 13834 ∧
      t.fsBase = 0x6000 ∧ Eval.Live sp (registers 6) t.regs ∧
      t.regs 3 = Core.SequencePool.headers 4 ∧
      t.mem = Btcd.RiscV.storeLE 8 first.mem (sp + 1992#64) (Core.SequencePool.headers 4) := by
  have image := ((h.source.after one.reads.1).inputCode size).1
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have text := region_mapped image 13778 52
  have fetch := region_span ex (by decide +kernel : 13778 + 52 ≤ coreAMD64EvalScript.size)
  rw [← signature_eq] at text fetch
  have empty : readLE first.mem (Core.SequencePool.headers 4) 8 = 0 :=
    (one.readAt (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans h.pair.1.head.1.1
  have arg := (one.reads.2 160 8 (by decide)).trans h.control.fields.main
  have run := popNullSignature (f := first.flags) (fs := first.fsBase) text fetch rfl
    one.regs.1 one.regs.2.1 one.stack arg (one.header h.head) empty
    (readable (by decide)) (readable (by decide)) (writable (by decide) (by decide))
    h.resources.2.1.2.1
  rw [show coreAMD64EvalScriptBase + 13778#64 + 0 = first.pc from one.pc.symm] at run
  obtain ⟨_, t, path, loc, tls, rsp, bp, script, dst, mem⟩ := run
  exact ⟨t, path, loc, tls.trans one.tls, ⟨rsp, bp, script.trans one.regs.2.2⟩, dst, mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
