import BtcLean.Impl.ISA.RV64.ExecuteDispatch

/-!
  # The RV64 dispatcher branch for OP_0

  The dispatcher switches on the same opcode record that Step
  recovered from the tokenizer. Its 104-byte frame extends below
  the previous parser frame. The argument slots belong to the
  opcode method.

  Checked claims:
  * The dispatcher saves the link and data pointer.
  * A zero opcode reaches the main stack growth test.
  * For an empty stack with capacity 1003 the linked code skips growth.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp vm main : Word}

/-- The two saved words on entry to dispatchOpcode. -/
def dispatchStores (m : Memory) (sp link data : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 0) link) (sp + 128) data

/-- The prologue writes the link and payload pointer and leaves
the record and engine registers intact. -/
theorem dispatchEntry (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (safe : DisjointRead sp 136 btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (write : Span p.writable sp 136) (align : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 104) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 104).toNat) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 48 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.mem = dispatchStores m sp (r 1) (r 12)) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block image
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block image
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both writes remain inside the 104-byte frame and the argument
slots provided by executeOpcode. -/
theorem dispatchStores_framed (m : Memory) (sp link data : Word) :
    Framed m (dispatchStores m sp link data) sp 136 :=
  Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))

/-- The zero record falls through the linked comparisons, saves
the engine receiver and branches to the inlined OP_0 push. -/
theorem selectZero (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (safe : DisjointRead sp 136 btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (write : Span p.writable sp 136) (align : sp.toNat % 8 = 0)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = 0)
    (top : r 2 = sp) (ptr : r 10 = vm) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 48, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 100 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.mem = storeLE 8 m (sp + 112) vm) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte]
  rw [ite_eq_right (by decide)]
  iterate 5 rv_block mapped
  simp only [top, ptr, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 vm (safe.storeField 112 8 (by decide))
  rv_block image
  exact ⟨_, .refl, rfl, top, rfl, ptr, rfl⟩

/-- The stack capacity from NewEngine accepts one item without
invoking growslice. The selected slot is the first in the array. -/
theorem skipGrowth (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (empty : SliceAt m (vm + 288) main 0 1003) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 100, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 178 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = main ∧ t.regs 10 = vm ∧ t.regs 11 = 1 ∧ t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using empty.1
  have len : readLE m (vm + 296) 8 = 0 := by simpa [BitVec.add_assoc] using empty.2.1
  have cap : readLE m (vm + 304) 8 = 1003 := by simpa [BitVec.add_assoc] using empty.2.2
  rv_block mapped
  simp only [ptr, data, len, cap]
  iterate 3 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, ptr, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
