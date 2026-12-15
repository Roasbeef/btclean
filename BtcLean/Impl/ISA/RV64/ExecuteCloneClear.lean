import BtcLean.Impl.ISA.RV64.ExecuteCloneReserve

/-!
  # Clearing the second message local on RV64

  Checked claims:
  * The helper clears all eight local words and keeps the output table pointer.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

private theorem extend {a off : Word} {n : Nat} (next : off = BitVec.ofNat 64 n)
    (fits : n + 8 ≤ 2 ^ 64) :
    storeLE 8 (storeLE n m a 0) (a + off) 0 = storeLE (n + 8) m a 0 := by
  rw [next, clear_adjacent _ _ _ _ fits]

private theorem cleared {n : Nat} {pc : Word} {post : State → Prop}
    (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (safe : DisjointRead sp 248 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (fits : 136 + n ≤ 248)
    (next : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx
        (storeLE n m (sp + 136) 0) →
      CheckedArrives p ⟨pc, r, storeLE n m (sp + 136) 0⟩ post) :
    CheckedArrives p ⟨pc, r, storeLE n m (sp + 136) 0⟩ post :=
  next (mapped.afterStore n 0 (safe.storeField 136 n fits))

/-- The second local is zeroed before writing the original version
and copied table headers. -/
theorem cloneClear (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (safe : DisjointRead sp 248 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (write : Span p.writable sp 248) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 114, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 150 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.mem = storeLE 64 m (sp + 136) 0) := by
  have span : Span p.writable (sp + 136) 64 := write.field 136 64 (by decide)
  have baseAlign := (Spend.rvSlot (off := 136) (n := 8) write aligned
    (by decide) (by decide) (by decide)).1
  rv_block mapped
  simp only [top, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 7
    apply cleared mapped safe (by decide)
    intro image
    rv_block image
    simp only [← BitVec.add_assoc sp 136, store64]
    refine ⟨Spend.rvSlot span baseAlign (by decide) (by decide) (by decide), ?_⟩
    rw [extend (by decide) (by decide)]
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
