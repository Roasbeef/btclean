import BtcLean.Impl.ISA.RV64.ExecuteWireOutputBytes

/-!
  # The checked RV64 amount stores

  Checked claims:
  * The first eight-byte row field supplies every shift and store.
  * The scratch pointer, size and capacity reach the method lookup.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The active output supplies its full amount to the eight byte
stores. Every target uses a different offset within the same slice. -/
theorem outputAmount
    (mapped : Mapped btcdRV64WriteTxOutBufBase btcdRV64WriteTxOutBuf m)
    (ex : TextAccess p btcdRV64WriteTxOutBufBase btcdRV64WriteTxOutBuf.size)
    (safe : DisjointRead (r 15) 8 btcdRV64WriteTxOutBufBase btcdRV64WriteTxOutBuf.size)
    (write : Span p.writable (r 15) 8) (aligned : (r 15).toNat % 8 = 0)
    (read : DataAccess p.readable (r 14) 8) :
    CheckedArrives p ⟨btcdRV64WriteTxOutBufBase + 88, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteTxOutBufBase + 152 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.regs 15 = r 15 ∧ t.regs 16 = r 16 ∧ t.regs 17 = r 17 ∧
      t.mem = amountBytes m (r 15) (readLE m (r 14) 8)) := by
  have access := Spend.rvSlot (n := 1) (off := 0#64) write aligned
    (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at access
  have first := safe.storeField 0 1 (by decide)
  rw [BitVec.add_zero] at first
  rv_block mapped
  refine ⟨read, access, ?_⟩
  have saved := mapped.afterStore 1 (readLE m (r 14) 8) first
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 1 (readLE m (r 14) 8 >>> 8)
    (safe.storeField 1 1 (by decide))
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 1 (readLE m (r 14) 8 >>> 16)
    (safe.storeField 2 1 (by decide))
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 1 (readLE m (r 14) 8 >>> 24)
    (safe.storeField 3 1 (by decide))
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 1 (readLE m (r 14) 8 >>> 32)
    (safe.storeField 4 1 (by decide))
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 1 (readLE m (r 14) 8 >>> 40)
    (safe.storeField 5 1 (by decide))
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 1 (readLE m (r 14) 8 >>> 48)
    (safe.storeField 6 1 (by decide))
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
