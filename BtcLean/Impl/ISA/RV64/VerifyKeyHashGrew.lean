import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthPreserve

/-!
  # The complete RV64 transition to allocated storage

  The original frame contains the caller link and guard. The two
  concrete service replies leave them available to the common epilogue.

  Checked claims:
  * The nested calls and checked return preserve the original code and ABI.
  * The resulting object records the fresh pointer, capacity and count.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {cap total : Nat} {keep : Word → Prop}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The growth routine returns after one allocation, the exact old
header copy and three stores in the original prevector. -/
structure Grew (keep : Word → Prop) (width cap : Nat) (s t : State) : Prop where
  /-- The external calls are at their resolved entries and a checked RET follows. -/
  path : ∃ a b, AfterMalloc keep width cap s a ∧ AfterMemcpy s.regs width cap a b ∧
    Returns permissions b (· = t) ∧ t.mem = growthObject b.mem width cap
  /-- The linked builder resumes after the capacity call. -/
  pc : t.pc = coreRV64BuildSignatureScriptBase + 490
  /-- All nonvolatile registers hold their original values. -/
  regs : GetOp.Restored s.regs t.regs
  /-- The original script and service code still reside at their linked addresses. -/
  mapped : ∀ bytes, ScriptImage bytes s.mem → ScriptImage bytes t.mem

/-- The real nested return follows the metadata stores after both
calls, restoring the old link and the complete register frame. -/
theorem AfterMemcpy.finish (h : AfterMemcpy s.regs width cap t u)
    (start : AfterMalloc keep width cap s t) (image : ScriptImage script s.mem)
    (size : script.length ≤ 10000) (few : width ≤ 3)
    (top : s.regs 2 = builderFrame) (ra : s.regs 1 = coreRV64BuildSignatureScriptBase + 490)
    (guard : readLE s.mem 0x6028 8 = 0xc0ffee) :
    ∃ z, Grew keep width cap s z := by
  have limit : width ≤ 784 := by omega
  have loaded := (start.image image).buffer h.copied.1 limit
  have code := loaded.mapped size (imageIndex coreRV64PrevectorChangeBase) rfl (by decide)
  have ex := executable .prevectorChange (by decide)
  obtain ⟨v, path, pc, liveAt, mem⟩ :=
    publishGrowth code ex h.regs h.args.1 h.args.2.1 h.args.2.2
  rw [← h.pc] at path
  have stack : Framed s.mem t.mem insertFrame 64 := start.mem.symm ▸ growthSave_frame _ _
  have writes : Framed u.mem v.mem pushObject 32 := mem.symm ▸ growthObject_frame _ _ _
  have words : InsertSaved s.regs t.mem := start.mem.symm ▸ growthSave_words _ _
  have saved := (words.buffer h.copied.1 few).after writes
  have canary : readLE v.mem 0x6028 8 = 0xc0ffee := by
    rw [writes _ _ (away (by decide)), h.copied.1 _ _ (bufferGap limit (by decide)),
      stack _ _ (away (by decide)), guard]
  have even : s.regs 1 &&& ~~~1 = s.regs 1 := by rw [ra]; decide
  have done := growthReturn (path.mapped code ex.2) ex liveAt saved top even canary
  rw [← pc] at done
  obtain ⟨pre, z, run, ret, last, link, regs, heap⟩ := Returns.prepend path done
  refine ⟨z, ⟨t, u, start, h, ⟨pre, z, run, ret, last, rfl⟩, heap.trans mem⟩,
    link.trans ra, regs, ?_⟩
  intro bytes original
  exact ((start.image original).buffer h.copied.1 limit).trace (run.tail last)

/-- All requests above the inline threshold and within the measured
element bound return from growth when the caller has fresh space. -/
theorem GrowthArgs.complete (h : GrowthArgs r ptr n width total s)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (count : readLE s.mem (pushObject + 28) 4 = word width)
    (guard : readLE s.mem 0x6028 8 = 0xc0ffee)
    (one : 1 ≤ width) (few : width ≤ 3) (large : 28 < total) (limit : total ≤ 523)
    (fresh : Core.Heap.Fresh keep permissions.readable permissions.writable 0 0
      signatureBuffer (Spend.signatureCapacity total)) :
    ∃ z, Grew keep width (Spend.signatureCapacity total) s z := by
  obtain ⟨t, allocated⟩ := h.allocate image size count guard few large limit fresh
  obtain ⟨u, copied⟩ := allocated.copy image size one few
  exact copied.finish allocated image size few h.2.2.2.2.2.2.1.1 h.2.1 guard

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
