import BtcLean.Impl.ISA.RV64.ExecuteHashRoom

/-!
  # The RV64 HASH160 stack stores

  Checked claims:
  * With the write barrier disabled the handler stores the new
    depth and a twenty-byte slice header at the previous depth.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra : Word} {s : State}



variable {vm main : Word} {d : Nat}

/-- The linked stores implement the common stack update for a slice
whose length and capacity are both twenty, with the actual allocated
pointer in register six. -/
theorem storeHash (mapped : Mapped btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160 m)
    (ex : TextAccess p btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (safe : DisjointRead vm 440 btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (slot : DisjointRead (StackPush.slot main d) 24 btcdRV64OpcodeHash160Base
      btcdRV64OpcodeHash160.size)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (items : Span p.writable (StackPush.slot main d) 24)
    (aligned : (StackPush.slot main d).toNat % 8 = 0)
    (engineFlag : DisjointRead vm 440 btcdRV64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (ptr : r 5 = vm) (array : r 10 = main) (len : r 11 = word (d + 1)) :
    CheckedArrives p ⟨btcdRV64OpcodeHash160Base + 338, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeHash160Base + 394 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = StackPush.write m vm main d (r 6) 20 20) := by
  rv_block mapped
  simp only [ptr, len, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (word (d + 1)) (safe.storeField 296 8 (by decide))
  rv_block image
  simp only [len, array, BitVec.ofNat_eq_ofNat, ← BitVec.add_assoc, store64]
  rw [slotAddress main d]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have mid := image.afterStore 8 20 (slot.storeField 8 8 (by decide))
  rv_block mid
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have last := mid.afterStore 8 20 (slot.storeField 16 8 (by decide))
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
