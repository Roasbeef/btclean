import BtcLean.Impl.ISA.X86.ExecuteHandler
import BtcLean.Impl.ISA.RV64.ExecuteZeroPush

/-!
  # The inlined x86-64 OP_0 push

  The empty main stack has space for 1003 entries. The dispatcher
  takes the in-place append branch, increments the depth and sets
  all three words of the first item to zero.

  Checked claims:
  * The handler needs no stack growth for the first push.
  * The linked stores implement the same nil-slice push as RV64.
  * Two checked returns forward the nil error to Step.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.Execute (pushedZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp fs vm main : Word} {f : Flags}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The first append reuses the existing backing array without
calling growslice. The new length is one. -/
theorem skipGrowth (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (read : UserSpan p.readable vm 440)
    (ptr : r 0 = vm) (empty : SliceAt m (vm + 288) main 0 1003) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase + 61, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 166 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 2 = main ∧ t.regs 0 = vm ∧ t.regs 3 = 1 ∧ t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using empty.1
  have len : readLE m (vm + 296) 8 = 0 := by simpa [BitVec.add_assoc] using empty.2.1
  have cap : readLE m (vm + 304) 8 = 1003 := by simpa [BitVec.add_assoc] using empty.2.2
  x86_block mapped
  simp only [zeroAdd, ptr, data, len, cap]
  iterate 3 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ptr, rfl, rfl⟩
  dsimp only
  decide

/-- The length store and three item stores implement the shared
push model with the write barrier disabled. -/
theorem pushZero (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (safe : DisjointRead vm 440 btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (slot : DisjointRead main 24 btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (write : UserSpan p.writable vm 440) (items : UserSpan p.writable main 24)
    (engineFlag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (slotFlag : DisjointRead main 24 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (ptr : r 0 = vm) (array : r 2 = main) (len : r 3 = 1) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase + 166, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 226 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = pushedZero m vm main) := by
  x86_block mapped
  simp only [zeroAdd, ptr, len]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have image := mapped.afterStore 8 1 (safe.storeField 296 8 (by decide))
  x86_block image
  simp only [zeroAdd, len, array]
  refine ⟨items.field 8 8 (by decide), ?_⟩
  have mid := image.afterStore 8 0 (slot.storeField 8 8 (by decide))
  x86_block mid
  simp only [zeroAdd, array]
  refine ⟨items.field 16 8 (by decide), ?_⟩
  have last := mid.afterStore 8 0 (slot.storeField 16 8 (by decide))
  x86_block last
  refine ⟨barrier, ?_⟩
  erw [(slotFlag.storeField 16 8 (by decide)).read_store,
    (slotFlag.storeField 8 8 (by decide)).read_store,
    (engineFlag.storeField 296 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  x86_block last
  simp only [zeroAdd, array]
  refine ⟨items.field 0 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The dispatcher returns the two nil error words to executeOpcode
through the saved link and restores the old base pointer. -/
theorem leaveZero (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + (-64))
    (bp : readLE m (sp + 32#64) 8 = sp + 112)
    (link : readLE m (sp + 40#64) 8 = btcdAMD64ExecuteOpcodeBase + 624) :
    RunToRet (some p) ⟨btcdAMD64DispatchOpcodeBase + 226, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteOpcodeBase + 624 ∧ t.regs 4 = sp + 48 ∧ t.regs 5 = sp + 112 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, bp, link]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), by decide,
    trivial, rfl, trivial⟩

/-- The opcode method forwards both error words to Step, restoring
its saved base pointer and the stack pointer at the call. -/
theorem leaveOpcode (mapped : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 48)
    (bp : readLE m (sp + 112#64) 8 = sp + 368)
    (link : readLE m (sp + 120#64) 8 = btcdAMD64EngineStepBase + 331) :
    RunToRet (some p) ⟨btcdAMD64ExecuteOpcodeBase + 624, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase + 331 ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = sp + 368 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd, bp, link]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), by decide,
    trivial, rfl, trivial⟩

end BtcLean.Impl.ISA.X86.Execute
