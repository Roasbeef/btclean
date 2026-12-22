import RattleEmptyRoundTrip

/-!
  # Publishing the empty CHECKSIG result in the linked Go stack

  Checked claims:
  * The engine depth grows by one and the selected slot receives three zeros.
  * The two length stores precede the checked barrier read and pointer store.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.Btcd.RiscV (DisjointRead)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.Execute

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add _

/-- The checked depth update and barrier test publish a nil slice in the selected slot. -/
theorem store_empty_result (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (safe : DisjointRead vm 440 btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (slot : DisjointRead (StackPush.slot main d) 24
      btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (write : UserSpan p.writable vm 440) (items : UserSpan p.writable (StackPush.slot main d) 24)
    (engineFlag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (aligned : vm.toNat % 8 = 0) (arraySlot : (StackPush.slot main d).toNat % 8 = 0)
    (recv : r 2 = vm) (array : r 0 = main)
    (depth : r 3 = word (d + 1)) :
    Segment p ⟨btcdAMD64OpcodeCheckSigBase + 2903, r, f, m, fs⟩ (fun k t => k = 7 ∧
      t.pc = btcdAMD64OpcodeCheckSigBase + 2963 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = StackPush.write m vm main d 0 0 0) := by
  rattle_block mapped
  simp only [zeroAdd, recv, depth]
  refine ⟨Spend.xSlot write (by decide), frame_slot aligned (by decide), ?_⟩
  have image := mapped.afterStore 8 (word (d + 1)) (safe.storeField 296 8 (by decide))
  rattle_block image
  simp only [zeroAdd, depth, array, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 8 8 (by decide), frame_slot arraySlot (by decide), ?_⟩
  have mid := image.afterStore 8 0 (slot.storeField 8 8 (by decide))
  rattle_block mid
  simp only [zeroAdd, array, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 16 8 (by decide), frame_slot arraySlot (by decide), ?_⟩
  have last := mid.afterStore 8 0 (slot.storeField 16 8 (by decide))
  rattle_block last
  refine ⟨barrier, ?_⟩
  erw [(slotFlag.storeField 16 8 (by decide)).read_store,
    (slotFlag.storeField 8 8 (by decide)).read_store,
    (engineFlag.storeField 296 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  rattle_block last
  simp only [zeroAdd, array, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 0 8 (by decide), ?_, ?_⟩
  · exact frame_slot arraySlot (by decide)
  exact Segment.stop (by dsimp only; decide)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#assert_axioms store_empty_result

end BtcLean.Impl.ISA.X86.Rattle
