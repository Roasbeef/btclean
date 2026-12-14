import BtcLean.Impl.ISA.RV64.ExecuteEqualObject
import BtcLean.Impl.ISA.RV64.ExecuteHashStore

/-!
  # Publishing the RV64 equality result

  Checked claims:
  * The incremented stack depth fits the existing allocation.
  * The linked stores write the depth and the actual result header
    after testing the write barrier.
  * The handler restores the caller link and returns a nil error.
-/
namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra vm g : Word} {s t : State}



variable {main : Word} {d slots : Nat}
/-- Recovering the receiver and the three stack words takes the
in-place branch when the incremented depth fits the allocation. -/
theorem equalRoom (mapped : Mapped btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual m)
    (ex : TextAccess p btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size)
    (top : r 2 = sp) (slot : DataAccess p.readable (sp + 160) 8)
    (receiver : readLE m (sp + 160) 8 = vm)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (head : SliceAt m (vm + 288) main (word d) (word slots))
    (room : d < slots) (fit : slots < 2 ^ 64) :
    CheckedArrives p ⟨btcdRV64OpcodeEqualBase + 144, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeEqualBase + 232 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 6 = vm ∧ t.regs 5 = r 5 ∧ t.regs 8 = main ∧ t.regs 11 = word (d + 1) ∧
      t.regs 10 = r 10 ∧
      t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using head.1
  have depth : readLE m (vm + 296) 8 = word d := by simpa [BitVec.add_assoc] using head.2.1
  have cap : readLE m (vm + 304) 8 = word slots := by simpa [BitVec.add_assoc] using head.2.2
  rv_block mapped
  rw [top, receiver, depth, data, cap]
  refine ⟨slot, Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  have fresh : word d + 1 = word (d + 1) := by simp [word, BitVec.ofNat_add]
  rw [fresh]
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt
    (show d + 1 < 2 ^ 64 by omega)]
  rw [ite_eq_left (decide_eq_true (show d + 1 ≤ slots by omega))]
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The reserved slot receives the actual pointer and equal length
and capacity carried in registers ten and five. -/
theorem storeEqual (mapped : Mapped btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual m)
    (ex : TextAccess p btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size)
    (safe : DisjointRead vm 440 btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size)
    (slot : DisjointRead (StackPush.slot main d) 24 btcdRV64OpcodeEqualBase
      btcdRV64OpcodeEqual.size)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (items : Span p.writable (StackPush.slot main d) 24)
    (aligned : (StackPush.slot main d).toNat % 8 = 0)
    (engineFlag : DisjointRead vm 440 btcdRV64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (ptr : r 6 = vm) (array : r 8 = main) (len : r 11 = word (d + 1)) :
    CheckedArrives p ⟨btcdRV64OpcodeEqualBase + 232, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeEqualBase + 286 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = StackPush.write m vm main d (r 10) (r 5) (r 5)) := by
  rv_block mapped
  simp only [ptr, len, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (word (d + 1)) (safe.storeField 296 8 (by decide))
  rv_block image
  simp only [len, array, BitVec.ofNat_eq_ofNat, ← BitVec.add_assoc, store64]
  rw [slotAddress main d]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have mid := image.afterStore 8 (r 5) (slot.storeField 8 8 (by decide))
  rv_block mid
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have last := mid.afterStore 8 (r 5) (slot.storeField 16 8 (by decide))
  rv_block last
  refine ⟨barrier, ?_⟩
  erw [(slotFlag.storeField 16 8 (by decide)).read_store,
    (slotFlag.storeField 8 8 (by decide)).read_store,
    (engineFlag.storeField 296 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  rv_block last
  refine ⟨?_, _, .refl, rfl, rfl, rfl, ?_⟩
  · simpa using Spend.rvSlot items aligned (off := 0) (n := 8) (by decide) (by decide) (by decide)
  simp [StackPush.write, store64]


/-- The checked epilogue restores the 120-byte handler frame and
returns a nil error at the wrapper's continuation. -/
theorem leaveEqual (mapped : Mapped btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual m)
    (ex : TextAccess p btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64OpcodeEqualBase + 286, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 120 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩


end BtcLean.Impl.ISA.RV64.Execute
