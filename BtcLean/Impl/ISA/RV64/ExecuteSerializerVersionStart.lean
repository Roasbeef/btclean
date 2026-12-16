import BtcLean.Impl.ISA.RV64.ExecuteSerializerPublish

/-!
  # RV64 transaction-body frame and initial saves

  Checked claims:
  * The measured guard admits the local frame and three pointer slots.
  * All eight writer arguments survive until the capacity check.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The first four saved words are the link, the two writer words and the scratch pointer. -/
def versionFrame (m : Memory) (sp link table receiver ptr : Word) : Memory :=
  let m := storeLE 8 m (sp + 0) link
  let m := storeLE 8 m (sp + 128) table
  let m := storeLE 8 m (sp + 136) receiver
  storeLE 8 m (sp + 152) ptr

/-- The initial saves stay inside the new frame and the incoming spill area. -/
theorem versionFrame_frame (link table receiver ptr : Word) :
    Scan.Framed m (versionFrame m sp link table receiver ptr) sp 176 := by
  unfold versionFrame
  iterate 4 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The body passes its stack check, saves the caller's link twice
in the same slot and spills the writer and scratch pointer. -/
theorem serializerStartVersion
    (mapped : Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody m)
    (ex : TextAccess p btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (safe : DisjointRead sp 176 btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (write : Span p.writable sp 176) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 112) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) :
    CheckedArrives p ⟨btcdRV64TxEncodeBodyBase, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBodyBase + 66 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      t.regs 16 = r 16 ∧ t.regs 17 = r 17 ∧
      t.mem = versionFrame m sp (r 1) (r 11) (r 12) (r 15)) := by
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
  iterate 3
    rv_block saved
    simp only [BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  exact ⟨_, .refl, rfl, BitVec.add_zero _, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
