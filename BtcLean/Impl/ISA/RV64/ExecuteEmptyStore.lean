import BtcLean.Impl.ISA.RV64.ExecuteEmptyResult

/-!
  # The RV64 stores for a false empty-signature result

  This branch writes three zero words, using the array and length
  from its own capacity check. The runtime write barrier is disabled.

  Checked claims:
  * The handler increments the depth and writes the canonical nil slice.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {main : Word} {d : Nat}

private def publishAt := btcdRV64OpcodeCheckSigBase + 2466

private def publishCode := isa_region btcdRV64OpcodeCheckSig 2466 50

private theorem publicationSite
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (safe : DisjointRead vm 440 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (slot : DisjointRead (StackPush.slot main d) 24 btcdRV64OpcodeCheckSigBase
      btcdRV64OpcodeCheckSig.size) :
    Mapped publishAt publishCode.val m ∧ TextAccess p publishAt publishCode.val.size ∧
    DisjointRead vm 440 publishAt publishCode.val.size ∧
    DisjointRead (StackPush.slot main d) 24 publishAt publishCode.val.size := by
  rw [publishCode.property]
  exact ⟨region_mapped mapped 2466 50, ⟨by decide, region_span ex.2 (off := 2466)
    (len := 50) (by decide)⟩, region_apart safe (off := 2466) (len := 50) (by decide),
    region_apart slot (off := 2466) (len := 50) (by decide)⟩

/-- The checked depth update and barrier test publish a nil slice in the selected slot. -/
theorem storeEmptyResult (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (safe : DisjointRead vm 440 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (slot : DisjointRead (StackPush.slot main d) 24 btcdRV64OpcodeCheckSigBase
      btcdRV64OpcodeCheckSig.size)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (items : Span p.writable (StackPush.slot main d) 24)
    (aligned : (StackPush.slot main d).toNat % 8 = 0)
    (engineFlag : DisjointRead vm 440 btcdRV64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (ptr : r 5 = vm) (array : r 10 = main) (len : r 11 = word (d + 1)) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2466, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2516 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = StackPush.write m vm main d 0 0 0) := by
  obtain ⟨code, access, clear, room⟩ := publicationSite mapped ex safe slot
  change CheckedArrives p ⟨publishAt, _, _⟩ _
  rv_block code
  simp only [ptr, len, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := code.afterStore 8 (word (d + 1)) (clear.storeField 296 8 (by decide))
  rv_block image
  simp only [len, array, BitVec.ofNat_eq_ofNat, ← BitVec.add_assoc, store64]
  rw [slotAddress main d]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have mid := image.afterStore 8 0 (room.storeField 8 8 (by decide))
  rv_block mid
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have last := mid.afterStore 8 0 (room.storeField 16 8 (by decide))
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
