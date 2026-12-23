import BtcLean.Impl.ISA.RV64.ExecutePushReturn

/-!
  # RV64 OP_0 at any depth with spare capacity

  OP_0 has its own dispatcher branch. The header supplies the current
  stack depth and capacity. The branch increments the depth and writes
  a nil slice in the first unused slot even above a nonempty prefix.

  Checked claims:
  * The linked OP_0 capacity test skips growth when there is room.
  * With the barrier disabled, the four checked stores implement
    the shared stack update at the original depth.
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

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

variable {main ra : Word} {d slots : Nat}

/-- The loaded stack length and capacity allow the OP_0 branch to
increment the depth without a growth call. -/
theorem nilRoom (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (header : SliceAt m (vm + 288) main (word d) (word slots))
    (space : d < slots) (bound : slots < 2 ^ 63) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 100, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 178 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = main ∧ t.regs 10 = vm ∧ t.regs 11 = word (d + 1) ∧
      t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using header.1
  have len : readLE m (vm + 296) 8 = word d := by simpa [BitVec.add_assoc] using header.2.1
  have cap : readLE m (vm + 304) 8 = word slots := by simpa [BitVec.add_assoc] using header.2.2
  have plus : word d + 1 = word (d + 1) := by rw [word, word, BitVec.ofNat_add]; rfl
  have fits : (word (d + 1)).toNat ≤ (word slots).toNat := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  rv_block mapped
  simp only [ptr, data, len, cap]
  iterate 3 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [plus, ite_eq_left (decide_eq_true fits)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, ptr, rfl, rfl⟩

/-- The dispatcher writes the increased depth and a zero length,
capacity and pointer to the next stack slot. -/
theorem storeNil (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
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
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 178, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 228 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = StackPush.write m vm main d 0 0 0) := by
  rv_block mapped
  simp only [ptr, len, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (word (d + 1)) (safe.storeField 296 8 (by decide))
  rv_block image
  simp only [len, array, BitVec.ofNat_eq_ofNat, ← BitVec.add_assoc, store64]
  rw [slotAddress main d]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have mid := image.afterStore 8 0 (slot.storeField 8 8 (by decide))
  rv_block mid
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have last := mid.afterStore 8 0 (slot.storeField 16 8 (by decide))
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

end BtcLean.Impl.ISA.RV64.Execute
