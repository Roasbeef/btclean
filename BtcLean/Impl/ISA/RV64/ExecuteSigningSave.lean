import BtcLean.Impl.ISA.RV64.ExecuteLegacyDigestCall

/-!
  # Saving the RV64 legacy digest arguments

  Checked claims:
  * The split-stack guard permits the 240-byte frame.
  * The checked stores retain the link, script pointer, full method,
    selected transaction, input index and masked base method.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word}

/-- The linked frame uses two four-byte fields and four full words.
The two saves of the same link collapse to one. -/
def signingSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 0) (r 1)
  let m := storeLE 8 m (sp + 248) (r 10)
  let m := storeLE 4 m (sp + 272) (r 13)
  let m := storeLE 8 m (sp + 280) (r 14)
  let m := storeLE 8 m (sp + 288) (r 15)
  storeLE 4 m (sp + 52) (r 13 &&& 31)

/-- All six distinct slots fit in the new frame and incoming argument area. -/
theorem signingSaved_frame : Framed m (signingSaved m sp r) sp 296 := by
  unfold signingSaved
  iterate 6 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The real prologue keeps the complete script and transaction arguments
in registers while isolating the low five method bits for comparison. -/
theorem signingSave (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (safe : DisjointRead sp 296 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 240) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2 + -112).toNat) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 70 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = signingSaved m sp r ∧ t.regs 5 = (r 13 &&& 31) ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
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
  intro first
  rv_block first
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have next := first.afterStore 4 (r 13) (safe.storeField 272 4 (by decide))
  iterate 2
    rv_block next
    simp only [BitVec.reduceAdd, store64]
    apply frameStore next safe write aligned (by decide) (by decide)
    intro next
  rv_block next
  simp only [BitVec.reduceAdd]
  exact ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), _, .refl,
    rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
