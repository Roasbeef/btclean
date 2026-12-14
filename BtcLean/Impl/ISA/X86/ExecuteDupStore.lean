import BtcLean.Impl.ISA.X86.ExecuteDupLoad

/-!
  # Appending the top slice in x86-64 DupN

  The append copies a slice header into the next slot. Both
  headers continue to point at the same bytes.

  Checked claims:
  * With the barrier off the checked stores update the depth,
    length, capacity and pointer, in that order.
  * The loop decrements its remaining count and exits after one append.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len cap : Word} {d : Nat}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The real append with a free slot uses the original payload
address. The single iteration reaches the nil error epilogue. -/
theorem dupStore (mapped : Mapped btcdAMD64DupNBase btcdAMD64DupN m)
    (ex : UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size)
    (safe : DisjointRead vm 440 btcdAMD64DupNBase btcdAMD64DupN.size)
    (slot : DisjointRead (StackPush.slot main d) 24 btcdAMD64DupNBase btcdAMD64DupN.size)
    (write : UserSpan p.writable vm 440) (items : UserSpan p.writable (StackPush.slot main d) 24)
    (engineFlag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (recv : r 0 = vm + 288) (one : r 3 = 1) (array : r 12 = main)
    (depth : r 11 = word (d + 1)) (data : r 9 = ptr) (size : r 10 = len)
    (capacity : r 2 = cap) :
    CheckedArrives p ⟨btcdAMD64DupNBase + 417, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DupNBase + 488 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = StackPush.write m vm main d ptr len cap) := by
  x86_block mapped
  simp only [zeroAdd, recv, depth, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have image := mapped.afterStore 8 (word (d + 1)) (safe.storeField 296 8 (by decide))
  x86_block image
  simp only [zeroAdd, depth, array, size, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 8 8 (by decide), ?_⟩
  have mid := image.afterStore 8 len (slot.storeField 8 8 (by decide))
  x86_block mid
  simp only [zeroAdd, array, capacity, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 16 8 (by decide), ?_⟩
  have last := mid.afterStore 8 cap (slot.storeField 16 8 (by decide))
  x86_block last
  refine ⟨barrier, ?_⟩
  erw [(slotFlag.storeField 16 8 (by decide)).read_store,
    (slotFlag.storeField 8 8 (by decide)).read_store,
    (engineFlag.storeField 296 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  x86_block last
  simp only [zeroAdd, array, data, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 0 8 (by decide), ?_⟩
  have saved := last.afterStore 8 ptr (slot.storeField 0 8 (by decide))
  x86_block saved
  rw [one, ite_eq_left (by decide)]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · dsimp only
    decide
  simp only [StackPush.write, show ∀ a : Word, a + 0 = a from fun a => BitVec.add_zero a]
  rfl

end BtcLean.Impl.ISA.X86.Execute
