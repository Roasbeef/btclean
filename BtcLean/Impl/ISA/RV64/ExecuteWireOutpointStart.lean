import BtcLean.Impl.ISA.RV64.ExecuteWireInputStart

/-!
  # The RV64 outpoint writer frame

  Checked claims:
  * The guarded prologue saves the real link and argument words.
  * The incoming caller link remains in its own slot.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The outpoint writer saves x1 at offset zero and spills its live arguments. -/
def outpointSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 0) (r 1)
  let m := storeLE 8 m (sp + 72) (r 14)
  let m := storeLE 8 m (sp + 96) (r 17)
  let m := storeLE 8 m (sp + 80) (r 15)
  let m := storeLE 8 m (sp + 56) (r 11)
  let m := storeLE 8 m (sp + 48) (r 10)
  m

/-- The saved fields fit in the declared frame and spill area. -/
theorem outpointSaved_frame (r : Nat → Word) :
    Scan.Framed m (outpointSaved m sp r) sp 104 := by
  unfold outpointSaved
  iterate 6 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The 40-byte frame saves x1 twice at the same address.
The caller's own link at offset 40 is outside all argument stores. -/
theorem outpointStart
    (mapped : Mapped btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf m)
    (ex : TextAccess p btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf.size)
    (safe : DisjointRead sp 104 btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf.size)
    (write : Span p.writable sp 104) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp + 40) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) :
    CheckedArrives p ⟨btcdRV64WriteOutPointBufBase, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteOutPointBufBase + 70 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 14 = r 14 ∧
      t.mem = outpointSaved m sp r) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  iterate 5
    rv_block saved
    simp only [BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  exact ⟨_, .refl, rfl, BitVec.add_zero _, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
