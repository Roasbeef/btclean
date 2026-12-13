import BtcLean.Impl.ISA.X86.ExecuteNumberBytes
import BtcLean.Impl.ISA.RV64.ExecuteNumberPush

/-!
  # Pushing the first positive Script number on x86-64

  The linked append increments the engine depth before storing the
  item header in the caller's array. The order of the four stores
  agrees with the RV64 implementation.

  Checked claims:
  * A first item needs no growth of the preallocated stack.
  * With the write barrier disabled PushInt installs the slice.
  * The linked epilogue returns to the saved dispatcher address.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute (pushedNumber)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf : Word} {s t start : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The first append reuses the existing backing array without
calling growslice. The new length is one. -/
theorem numberRoom (mapped : Mapped btcdAMD64PushIntBase btcdAMD64PushInt m)
    (ex : UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (read : UserSpan p.readable vm 440)
    (ptr : r 0 = vm + 288) (empty : SliceAt m (vm + 288) main 0 1003) :
    CheckedArrives p ⟨btcdAMD64PushIntBase + 97, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PushIntBase + 217 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = main ∧ t.regs 0 = vm + 288 ∧ t.regs 9 = 1 ∧
      t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧ t.mem = m) := by
  have data : readLE m (vm + 288#64) 8 = main := by simpa using empty.1
  have len : readLE m (vm + 296#64) 8 = 0 := by simpa [BitVec.add_assoc] using empty.2.1
  have cap : readLE m (vm + 304#64) 8 = 1003 := by simpa [BitVec.add_assoc] using empty.2.2
  x86_block mapped
  simp only [zeroAdd, ptr, BitVec.add_assoc, BitVec.reduceAdd, data, len, cap]
  iterate 3 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ptr, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The length store and three item stores implement the shared
number push with the write barrier disabled. -/
theorem pushNumber (mapped : Mapped btcdAMD64PushIntBase btcdAMD64PushInt m)
    (ex : UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (safe : DisjointRead vm 440 btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (slot : DisjointRead main 24 btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (write : UserSpan p.writable vm 440) (items : UserSpan p.writable main 24)
    (engineFlag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (slotFlag : DisjointRead main 24 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (ptr : r 0 = vm + 288) (array : r 10 = main) (len : r 9 = 1)
    (data : r 1 = buf) (size : r 2 = 1) (cap : r 3 = 9) :
    CheckedArrives p ⟨btcdAMD64PushIntBase + 217, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PushIntBase + 266 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = pushedNumber m vm main buf) := by
  x86_block mapped
  simp only [zeroAdd, ptr, len, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have image := mapped.afterStore 8 1 (safe.storeField 296 8 (by decide))
  x86_block image
  simp only [zeroAdd, len, array, size]
  refine ⟨items.field 8 8 (by decide), ?_⟩
  have mid := image.afterStore 8 1 (slot.storeField 8 8 (by decide))
  x86_block mid
  simp only [zeroAdd, array, cap]
  refine ⟨items.field 16 8 (by decide), ?_⟩
  have last := mid.afterStore 8 9 (slot.storeField 16 8 (by decide))
  x86_block last
  refine ⟨barrier, ?_⟩
  erw [(slotFlag.storeField 16 8 (by decide)).read_store,
    (slotFlag.storeField 8 8 (by decide)).read_store,
    (engineFlag.storeField 296 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  x86_block last
  simp only [zeroAdd, array, data]
  refine ⟨items.field 0 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The PushInt epilogue restores the dispatcher base pointer and
returns through the link saved by the positive handler. -/
theorem leavePushInt (mapped : Mapped btcdAMD64PushIntBase btcdAMD64PushInt m)
    (ex : UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (read : UserSpan p.readable sp 192) (top : r 4 = sp + 8)
    (saved : readLE m (sp + 112#64) 8 = bp)
    (link : readLE m (sp + 120#64) 8 = btcdAMD64DispatchOpcodeBase + 485) :
    RunToRet (some p) ⟨btcdAMD64PushIntBase + 266, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 485 ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd, saved, link]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), by decide,
    trivial, rfl, trivial⟩

end BtcLean.Impl.ISA.X86.Execute
