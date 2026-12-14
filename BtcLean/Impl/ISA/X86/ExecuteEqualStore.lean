import BtcLean.Impl.ISA.X86.ExecuteEqualBranch
import BtcLean.Impl.ISA.X86.ExecuteHashStore

/-!
  # Publishing the x86-64 equality result

  Checked claims:
  * The checked comparison pushes a slice onto the existing
    array when there is room and the barrier is disabled.
  * The length and capacity both come from RAX.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The spare-slot check reads all three stack words and keeps
the pointer and length of the new slice. -/
theorem equalRoom {slots : Nat}
    (mapped : Mapped btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual m)
    (ex : UserSpan p.executable btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
    (read : UserSpan p.readable sp 512) (engine : UserSpan p.readable vm 440)
    (top : r 4 = sp + 296) (recv : readLE m (sp + 448#64) 8 = vm)
    (head : SliceAt m (vm + 288) main (word d) (word slots))
    (room : d < slots) (fits : slots < 2 ^ 63) :
    CheckedArrives p ⟨btcdAMD64OpcodeEqualBase + 153, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeEqualBase + 288 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 2 = vm ∧ t.regs 9 = main ∧ t.regs 3 = word (d+1) ∧
      t.regs 0 = r 0 ∧ t.regs 1 = r 1 ∧ t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using head.1
  have depth : readLE m (vm + 296) 8 = word d := by simpa [BitVec.add_assoc] using head.2.1
  have max : readLE m (vm + 304) 8 = word slots := by simpa [BitVec.add_assoc] using head.2.2
  have next : word d + 1 = word (d + 1) := (BitVec.ofNat_add d 1).symm
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, recv, data, depth, max, next]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot engine (by decide),
    Spend.xSlot engine (by decide), Spend.xSlot engine (by decide), ?_⟩
  rw [ite_eq_left (by
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [word, BitVec.toNat_ofNat]
    omega)]
  refine ⟨?_, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The checked handler publishes the boolean result in the next stack slot. -/
theorem equalStore (mapped : Mapped btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual m)
    (ex : UserSpan p.executable btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
    (safe : DisjointRead vm 440 btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
    (slot : DisjointRead (StackPush.slot main d) 24
      btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
    (write : UserSpan p.writable vm 440) (items : UserSpan p.writable (StackPush.slot main d) 24)
    (engineFlag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (recv : r 2 = vm) (array : r 9 = main)
    (depth : r 3 = word (d + 1)) (data : r 1 = ptr) :
    CheckedArrives p ⟨btcdAMD64OpcodeEqualBase + 288, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeEqualBase + 340 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = StackPush.write m vm main d ptr (r 0) (r 0)) := by
  x86_block mapped
  simp only [zeroAdd, recv, depth]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have image := mapped.afterStore 8 (word (d + 1)) (safe.storeField 296 8 (by decide))
  x86_block image
  simp only [zeroAdd, depth, array, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 8 8 (by decide), ?_⟩
  have mid := image.afterStore 8 (r 0) (slot.storeField 8 8 (by decide))
  x86_block mid
  simp only [zeroAdd, array, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 16 8 (by decide), ?_⟩
  have last := mid.afterStore 8 (r 0) (slot.storeField 16 8 (by decide))
  x86_block last
  refine ⟨barrier, ?_⟩
  erw [(slotFlag.storeField 16 8 (by decide)).read_store,
    (slotFlag.storeField 8 8 (by decide)).read_store,
    (engineFlag.storeField 296 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  x86_block last
  simp only [zeroAdd, array, data, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 0 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · dsimp only
    decide
  rfl

end BtcLean.Impl.ISA.X86.Execute
