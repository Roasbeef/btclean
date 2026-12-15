import BtcLean.Impl.ISA.RV64.ExecuteSigningCopy

/-!
  # Preparing the RV64 transaction copy

  Checked claims:
  * The copy helper checks the stack and saves the signing caller's link.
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

/-- The copy helper saves the signing link and the source transaction
before clearing the 64-byte message local. -/
def cloneSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 0) (r 1)
  let m := storeLE 8 m (sp + 240) (r 10)
  storeLE 64 m (sp + 72) 0

/-- These stores stay inside the stack and its first argument slot. -/
theorem cloneSaved_frame : Framed m (cloneSaved m sp r) sp 248 := by
  unfold cloneSaved
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem extend {a off : Word} {n : Nat} (next : off = BitVec.ofNat 64 n)
    (fits : n + 8 ≤ 2 ^ 64) :
    storeLE 8 (storeLE n m a 0) (a + off) 0 = storeLE (n + 8) m a 0 := by
  rw [next, clear_adjacent _ _ _ _ fits]

private theorem cleared {n : Nat} {pc : Word} {post : State → Prop}
    (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (safe : DisjointRead sp 248 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (fits : 72 + n ≤ 248)
    (next : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx
        (storeLE n m (sp + 72) 0) →
      CheckedArrives p ⟨pc, r, storeLE n m (sp + 72) 0⟩ post) :
    CheckedArrives p ⟨pc, r, storeLE n m (sp + 72) 0⟩ post :=
  next (mapped.afterStore n 0 (safe.storeField 72 n fits))

/-- The checked prologue saves the link and clears all eight words. -/
theorem cloneStart (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (safe : DisjointRead sp 248 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (write : Span p.writable sp 248) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 232)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2 + -104).toNat)
    (guard : DataAccess p.readable (r 27 + 16) 8) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 72 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.mem = cloneSaved m sp r) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block saved
  simp only [BitVec.reduceAdd, store64]
  apply frameStore saved safe write aligned (by decide) (by decide)
  intro next
  have span : Span p.writable (sp + 72) 64 := write.field 72 64 (by decide)
  have baseAlign := (Spend.rvSlot (off := 72) (n := 8) write aligned
    (by decide) (by decide) (by decide)).1
  rv_block next
  simp only [BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 7
    apply cleared next safe (by decide)
    intro image
    rv_block image
    simp only [← BitVec.add_assoc sp 72#64, store64]
    refine ⟨Spend.rvSlot span baseAlign (by decide) (by decide) (by decide), ?_⟩
    erw [extend (by decide) (by decide)]
  exact ⟨_, .refl, rfl, BitVec.add_zero sp, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
