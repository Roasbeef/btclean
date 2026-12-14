import BtcLean.Impl.ISA.RV64.ExecutePushSelect
import BtcLean.Impl.ISA.StackPush

/-!
  # The inlined RV64 push of a data slice

  The dispatcher scales the incremented depth by 24 and subtracts one
  slot. This selects the original depth. With the write barrier disabled
  it stores the incoming pointer directly after length and capacity.

  Checked claims:
  * The checked address calculation selects the next unused slot.
  * The linked stores implement the common stack update exactly.
  * The dispatcher returns nil to its saved link on the push path.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp bp vm g data : Word} {r : Nat → Word} {m heap : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

variable {d : Nat} {main ra : Word}

/-- Scaling the incremented depth and subtracting one slot produces
the address of the original free slot. -/
theorem slotAddress (main : Word) (d : Nat) :
    24#64 * word (d + 1) + (-24#64) + main = StackPush.slot main d := by
  rw [StackPush.slot, word, word, BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.mul_add, BitVec.add_assoc (24#64 * _), BitVec.add_comm main]
  simp

/-- The linked push writes the new depth followed by the incoming
slice length, capacity and pointer, with no write barrier call. -/
theorem storePush (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (safe : DisjointRead vm 440 btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (slot : DisjointRead (StackPush.slot main d) 24 btcdRV64DispatchOpcodeBase
      btcdRV64DispatchOpcode.size)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (items : Span p.writable (StackPush.slot main d) 24)
    (aligned : (StackPush.slot main d).toNat % 8 = 0)
    (engineFlag : DisjointRead vm 440 btcdRV64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (ptr : r 10 = vm) (array : r 6 = main) (len : r 11 = word (d + 1)) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 334, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 388 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = StackPush.write m vm main d (r 12) (r 13) (r 14)) := by
  rv_block mapped
  simp only [ptr, len, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (word (d + 1)) (safe.storeField 296 8 (by decide))
  rv_block image
  simp only [len, array, BitVec.ofNat_eq_ofNat, ← BitVec.add_assoc, store64]
  rw [slotAddress main d]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have mid := image.afterStore 8 (r 13) (slot.storeField 8 8 (by decide))
  rv_block mid
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have last := mid.afterStore 8 (r 14) (slot.storeField 16 8 (by decide))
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

/-- The dispatcher restores the caller's stack pointer and returns
a nil error interface through the saved link. -/
theorem leavePush (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64DispatchOpcodeBase + 388, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 104 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
