import BtcLean.Impl.ISA.X86.ExecuteHashRoom

/-!
  # The x86-64 HASH160 stack stores

  Checked claims:
  * With a free slot and the barrier disabled, the opcode handler
    writes the stack depth and a slice with length and capacity twenty.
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

/-- The checked handler publishes the twenty-byte result in the next stack slot. -/
theorem hashStore (mapped : Mapped btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160 m)
    (ex : UserSpan p.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)
    (safe : DisjointRead vm 440 btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)
    (slot : DisjointRead (StackPush.slot main d) 24
      btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)
    (write : UserSpan p.writable vm 440) (items : UserSpan p.writable (StackPush.slot main d) 24)
    (engineFlag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (recv : r 2 = vm) (array : r 0 = main)
    (depth : r 6 = word (d + 1)) (data : r 1 = ptr) :
    CheckedArrives p ⟨btcdAMD64OpcodeHash160Base + 251, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeHash160Base + 312 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = StackPush.write m vm main d ptr 20 20) := by
  x86_block mapped
  simp only [zeroAdd, recv, depth]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have image := mapped.afterStore 8 (word (d + 1)) (safe.storeField 296 8 (by decide))
  x86_block image
  simp only [zeroAdd, depth, array, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 8 8 (by decide), ?_⟩
  have mid := image.afterStore 8 20 (slot.storeField 8 8 (by decide))
  x86_block mid
  simp only [zeroAdd, array, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 16 8 (by decide), ?_⟩
  have last := mid.afterStore 8 20 (slot.storeField 16 8 (by decide))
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
