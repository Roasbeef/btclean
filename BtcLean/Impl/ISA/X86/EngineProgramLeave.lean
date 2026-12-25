import BtcLean.Impl.ISA.RV64.EngineProgramStored
import BtcLean.Impl.ISA.X86.EngineSuccess
import BtcLean.Impl.ISA.X86.FetchPrevOutNone

/-!
  # x86-64 NewEngine with a witness program

  After copying the transaction the constructor tests for a witness program.
  When there is one and the caller supplied a hash cache, it looks up the spent
  output, stores the answer in the engine and returns.

  Checked claims:
  * The test leads to the linked lookup with the caller's fetcher.
  * The answer goes to three words of the engine, and the constructor returns
    the engine pointer with a nil error.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (withOutputs)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm ra itab obj bp fs : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The constructor calls the output lookup for a witness program when the
caller supplied a hash cache. It passes the transaction and the index. -/
theorem callFetch (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (engine : UserSpan p.readable vm 440) (read : UserSpan p.readable sp 296)
    (write : UserSpan p.writable sp 296)
    (stack : r 4 = sp + 8) (ptr : r 3 = vm) (program : readLE m (vm + 392) 8 ≠ 0)
    (cache : readLE m (sp + 280#64) 8 ≠ 0) (table : readLE m (sp + 208#64) 8 = itab)
    (data : readLE m (sp + 216#64) 8 = obj) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 2063, r, f, m, fs⟩ (fun s =>
      s.pc = btcdAMD64FetchInputPrevOutBase ∧ s.regs 4 = sp ∧ s.regs 5 = r 5 ∧
      s.regs 14 = r 14 ∧ s.fsBase = fs ∧ s.regs 46 = r 46 ∧ s.regs 47 = r 47 ∧
      s.regs 1 = itab ∧ s.regs 7 = obj ∧ s.regs 0 = r 0 ∧ s.regs 3 = r 2 ∧
      s.mem = storeLE 8 m sp (btcdAMD64NewEngineBase + 2217)) := by
  x86_block mapped
  simp only [zeroAdd, ptr]
  refine ⟨Spend.xSlot engine (by decide), ?_⟩
  rw [ite_eq_right (by simpa using program)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by simpa using cache)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, table, data]
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  have top : sp + 8 - 8 = sp := BitVec.add_sub_cancel _ _
  simp only [top]
  exact ⟨by simpa using write.field 0 8 (by decide),
    by change btcdAMD64FetchInputPrevOutBase.toNat < 2 ^ 47; decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The answer goes to the engine and the constructor returns. -/
theorem leaveFetch {q len cap : Word} (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead vm 440 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (engine : UserSpan p.writable vm 440) (read : UserSpan p.readable sp 296)
    (stack : r 4 = sp + 8) (slot : readLE m (sp + 184#64) 8 = vm)
    (saved : readLE m (sp + 192#64) 8 = bp) (address : readLE m (sp + 200#64) 8 = ra)
    (canonical : ra.toNat < 2 ^ 47) (apart : DisjointRead vm 440 sp 296)
    (flag : UserSpan p.readable btcdAMD64Barrier 4) (off : readLE m btcdAMD64Barrier 4 = 0)
    (away : DisjointRead vm 440 btcdAMD64Barrier 4)
    (answer : r 0 = q ∧ r 3 = len ∧ r 1 = cap) :
    RunToRet (some p) ⟨btcdAMD64NewEngineBase + 2217, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 208 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = withOutputs m vm q len cap ∧
      t.regs 0 = vm ∧ t.regs 3 = 0 ∧ t.regs 1 = 0) := by
  have access : Need (some p) (fun p => UserSpan p.executable btcdAMD64NewEngineBase
      btcdAMD64NewEngine.size) := Need.some.mpr ex
  have start : Framed m m vm 440 := fun _ _ _ => rfl
  obtain ⟨first, second, third⟩ := answer
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, slot, second]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot engine (by decide), ?_⟩
  have one := start.write (off := 112) (v := len) (width := 8) (by decide)
  have code := one.mapped safe mapped
  x86_block code
  simp only [zeroAdd, third]
  refine ⟨Spend.xSlot engine (by decide), ?_⟩
  have two := one.write (off := 120) (v := cap) (width := 8) (by decide)
  have code := two.mapped safe mapped
  x86_block code
  rw [show btcdAMD64NewEngineBase + (2233#64 + (7#64 + 8688272)) = btcdAMD64Barrier from rfl,
    two _ _ away, off, ite_eq_left (by decide)]
  refine ⟨flag, ?_⟩
  x86_block code
  simp only [zeroAdd, first]
  refine ⟨Spend.xSlot engine (by decide), ?_⟩
  have three := two.write (off := 104) (v := q) (width := 8) (by decide)
  have code := three.mapped safe mapped
  iterate 3 x86_block code
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  have held {off : Word} (fits : off.toNat + 8 ≤ 296) :
      readLE (withOutputs m vm q len cap) (sp + off) 8 = readLE m (sp + off) 8 :=
    three _ _ (by simpa using apart.field off.toNat 8 fits)
  unfold withOutputs at held ⊢
  rw [held (by decide), held (by decide), address, saved]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), canonical, rfl, rfl, rfl,
    rfl⟩

end BtcLean.Impl.ISA.X86.NewEngine
