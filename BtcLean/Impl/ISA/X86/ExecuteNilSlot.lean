import BtcLean.Impl.ISA.X86.ExecuteEmptyReturn

/-!
  # x86-64 OP_0 at any depth with spare capacity

  The nil-slice branch uses a different array register from ordinary
  data pushes. Its indexed stores select the same next slot.

  Checked claims:
  * The linked OP_0 capacity test skips growth whenever there is room.
  * With the barrier disabled the four checked stores append a nil
    slice above the existing items.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

variable {main ptr len capacity : Word} {d slots : Nat}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The OP_0 branch loads the backing array and increments the depth
without growing the stack when a slot remains. -/
theorem skipNilGrowth
    (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (read : UserSpan p.readable vm 440)
    (engine : r 0 = vm) (stack : SliceAt m (vm + 288) main (word d) (word slots))
    (room : d < slots) (bound : slots < 2 ^ 63) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase + 61, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 166 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 2 = main ∧ t.regs 0 = vm ∧ t.regs 3 = word (d + 1) ∧
      t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using stack.1
  have len : readLE m (vm + 296) 8 = word d := by simpa [BitVec.add_assoc] using stack.2.1
  have cap : readLE m (vm + 304) 8 = word slots := by simpa [BitVec.add_assoc] using stack.2.2
  have plus : word d + 1 = word (d + 1) := by rw [word, word, BitVec.ofNat_add]; rfl
  have fits : ¬(word slots).toNat < (word (d + 1)).toNat := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  x86_block mapped
  simp only [zeroAdd, engine, data, len, cap, plus]
  iterate 3 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by rw [Bool.not_eq_true', decide_eq_false_iff_not]; exact fits)]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, engine, rfl, rfl⟩
  dsimp only
  decide

/-- With the barrier disabled the dispatcher publishes the increased
depth and a three-word nil header in the slot above the old top. -/
theorem storeNil (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (safe : DisjointRead vm 440 btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (slot : DisjointRead (StackPush.slot main d) 24
      btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (write : UserSpan p.writable vm 440) (items : UserSpan p.writable (StackPush.slot main d) 24)
    (engineFlag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (engine : r 0 = vm) (array : r 2 = main) (depth : r 3 = word (d + 1)) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase + 166, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 226 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = StackPush.write m vm main d 0 0 0) := by
  x86_block mapped
  simp only [zeroAdd, engine, depth]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have image := mapped.afterStore 8 (word (d + 1)) (safe.storeField 296 8 (by decide))
  x86_block image
  simp only [zeroAdd, depth, array, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 8 8 (by decide), ?_⟩
  have mid := image.afterStore 8 0 (slot.storeField 8 8 (by decide))
  x86_block mid
  simp only [zeroAdd, array, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 16 8 (by decide), ?_⟩
  have last := mid.afterStore 8 0 (slot.storeField 16 8 (by decide))
  x86_block last
  refine ⟨barrier, ?_⟩
  erw [(slotFlag.storeField 16 8 (by decide)).read_store,
    (slotFlag.storeField 8 8 (by decide)).read_store,
    (engineFlag.storeField 296 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  x86_block last
  simp only [zeroAdd, array, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 0 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
