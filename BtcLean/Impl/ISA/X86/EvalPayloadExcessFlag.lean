import BtcLean.Impl.ISA.X86.EvalPayloadSequenceFinish

/-!
  # The first excess item in x86-64 EvalScript

  With an empty alternate stack the combined depth test fails
  on the insertion after depth 1000. The size-error path needs the
  two null alternate iterators left in registers by the depth test.

  Checked claims:
  * The linked depth comparison takes the branch at item 1001.
  * The optional error word receives SCRIPT_ERR_STACK_SIZE before cleanup.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)
open GetOp (deletePC)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp low fs err canary ret data stop array buf last a : Word} {items : Items}
  {k n cap count : Nat} {response : State → Option State} {s t : State} {script : Word}

/-- Inserting the first excess item reaches the error arm with
both alternate-stack iterators still null. -/
theorem SpareReady.excess (ready : SpareReady base sp fs script 1000 t)
    (mapped : Mapped base coreAMD64EvalScript t.mem)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size) :
    ∃ u, CheckedTrace p t u ∧ u.pc = base + 8016 ∧ u.fsBase = fs ∧
      u.mem = t.mem ∧ Live sp script u.regs ∧ u.regs 13 = 0 ∧ u.regs 15 = 0 := by
  obtain ⟨pc, regs, flags, heap, seg⟩ := t
  obtain ⟨atTest, tls, top, bp, depth, endAlt, alt, obj⟩ := ready
  dsimp only at atTest tls top bp depth endAlt alt obj mapped
  subst pc seg
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped mapped 0 2048
  have ex := region_span exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have checked : CheckedArrives p ⟨base + 684, regs, flags, heap, fs⟩ (fun u =>
      u.pc = base + 8016 ∧ u.fsBase = fs ∧ u.mem = heap ∧ Live sp script u.regs ∧
      u.regs 13 = 0 ∧ u.regs 15 = 0) := by
    x86_block code
    rw [endAlt, alt, depth, ite_eq_left (by decide)]
    exact ⟨(exec.2 8016 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ⟨top, bp, obj⟩,
      endAlt, alt⟩
  exact checked.2

namespace Excess

/-- The size error writes seven if a status pointer was supplied. -/
def report (m : Memory) (err : Word) : Memory :=
  if err = 0 then m else storeLE 4 m err 7

/-- Reporting the size error preserves every disjoint read. -/
theorem report_read (safe : err ≠ 0 → DisjointRead err 4 a n) :
    readLE (report m err) a n = readLE m a n := by
  unfold report
  split
  · rfl
  rename_i nz
  exact (safe nz).read_store _ _

private def codeBytes := isa_region coreAMD64EvalScript 8016 27

set_option maxHeartbeats 1500000 in
-- The two relative branches rejoin the common destructor after the optional store.
/-- The linked size-error branch reaches destruction with a false
result. A present status slot has already received error seven. -/
theorem mark (mapped : Mapped base coreAMD64EvalScript m)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (read : UserSpan p.readable sp 1848)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (cur : r 13 = 0) (endAlt : r 15 = 0)
    (slot : readLE m (sp + 152#64) 8 = err)
    (status : err ≠ 0 → Output p sp err 4) :
    CheckedArrives p ⟨base + 8016, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1344 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧
      t.regs 13 = 0 ∧ t.regs 15 = 0 ∧ t.regs 14 = 0 ∧ t.mem = report m err) := by
  have code := region_mapped mapped 8016 27
  have ex := region_span exec (show 8016 + 27 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [← codeBytes.property] at code ex
  have early := region_mapped mapped 0 2048
  have fetch := region_span exec (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← body_eq] at early fetch
  have valid := (fetch.2 1344 (by decide +kernel)).1
  rw [← BitVec.add_zero (base + 8016)]
  x86_block code
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [slot]
  by_cases absent : err = 0
  · rw [ite_eq_right (by simp [absent]), report, ite_eq_left absent]
    rw [show base + 8038#64 = (base + 8016) + 22#64 by rw [BitVec.add_assoc]; rfl]
    x86_block code
    exact ⟨valid, _, .refl, rfl, rfl, top, bp, cur, endAlt, rfl, rfl⟩
  rw [ite_eq_left (by simpa using absent), report, ite_eq_right absent]
  x86_block early
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, slot, addZero]
  refine ⟨Spend.xSlot read (by decide), (status absent).1, ?_⟩
  have now := mapStore (v := 7) early fetch (status absent).1
  x86_block now
  exact ⟨valid, _, .refl, rfl, rfl, top, bp, cur, endAlt, rfl, rfl⟩

end Excess

end BtcLean.Impl.ISA.X86.Eval.Payload
