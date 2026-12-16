import BtcLean.Impl.ISA.RV64.ExecuteWireTagFast

/-!
  # The RV64 binary fast encoder stack

  Checked claims:
  * The guard and actual double link store precede five argument stores.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The first five saved words leave the caller link undisturbed. -/
def fastSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 0) (r 1)
  let m := storeLE 8 m (sp + 192) (r 10)
  let m := storeLE 8 m (sp + 216) (r 13)
  let m := storeLE 8 m (sp + 224) (r 14)
  let m := storeLE 8 m (sp + 232) (r 15)
  storeLE 8 m (sp + 240) (r 16)

/-- All six distinct initial saves lie inside the local and caller slots. -/
theorem fastSaved_frame : Scan.Framed m (fastSaved m sp r) sp 248 := by
  unfold fastSaved
  iterate 6 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The real stack guard takes the non-growing branch, preserving
the argument registers and saving the link at the adjusted stack. -/
theorem wireTagPrologue
    (mapped : Mapped btcdRV64BinaryFastBase btcdRV64BinaryFast m)
    (ex : TextAccess p btcdRV64BinaryFastBase btcdRV64BinaryFast.size)
    (safe : DisjointRead sp 248 btcdRV64BinaryFastBase btcdRV64BinaryFast.size)
    (write : Span p.writable sp 248) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 184) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2 + -56).toNat) :
    CheckedArrives p ⟨btcdRV64BinaryFastBase, r, m⟩ (fun t =>
      t.pc = btcdRV64BinaryFastBase + 68 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 16 = r 16 ∧
      t.mem = fastSaved m sp r) := by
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
  iterate 5
    rv_block saved
    simp only [BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  exact ⟨_, .refl, rfl, BitVec.add_zero _, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
