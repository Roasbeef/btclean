import BtcLean.Impl.ISA.RV64.ExecuteWireOutputReturn

/-!
  # The RV64 base transaction lock time

  Checked claims:
  * The saved zero witness marker bypasses the witness loop.
  * The four stores preserve the low 32 bits of the header at offset 56.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The actual marker selects base encoding. The active header supplies
the lock time and the saved slice supplies its four-byte destination. -/
theorem wireLockBytes {ptr : Word} {v : BitVec 32}
    (mapped : Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody m)
    (ex : TextAccess p btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (safe : DisjointRead ptr 4 btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (write : Span p.writable ptr 4) (aligned : ptr.toNat % 8 = 0)
    (read : Span p.readable sp 176) (align : sp.toNat % 8 = 0)
    (lock : DataAccess p.readable (r 5 + 56) 4)
    (value : (readLE m (r 5 + 56) 4).truncate 32 = v)
    (top : r 2 = sp) (flag : readLE m (sp + 96) 8 = 0) (buf : readLE m (sp + 152) 8 = ptr) :
    CheckedArrives p ⟨btcdRV64TxEncodeBodyBase + 476, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBodyBase + 532 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 11 = ptr ∧ t.mem = versionBytes m ptr v) := by
  rv_block mapped
  rw [top, flag, ite_eq_left (by decide)]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  simp only [top, BitVec.reduceAdd, value, buf]
  refine ⟨lock, Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  have access := Spend.rvSlot (n := 1) (off := 0#64) write aligned
    (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at access
  have z := safe.storeField 0 1 (by decide)
  rw [BitVec.add_zero] at z
  have first : storeLE 1 m ptr (readLE m (r 5 + 56) 4) =
      storeLE 1 m ptr (v.signExtend 64) := by
    rw [← value]
    funext a
    unfold storeLE
    dsimp only
    split
    · rename_i hi
      rw [show (a - ptr).toNat = 0 by omega]
      generalize readLE m (r 5 + 56) 4 = y
      bv_decide
    rfl
  rw [first]
  refine ⟨access, ?_⟩
  have one := mapped.afterStore 1 (v.signExtend 64) z
  rv_block one
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have two := one.afterStore 1 ((v >>> 8).signExtend 64) (safe.storeField 1 1 (by decide))
  rv_block two
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have three := two.afterStore 1 ((v >>> 16).signExtend 64) (safe.storeField 2 1 (by decide))
  rv_block three
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
