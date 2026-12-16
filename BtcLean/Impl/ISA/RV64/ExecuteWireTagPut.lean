import BtcLean.Impl.ISA.RV64.ExecuteWireTagMethod

/-!
  # Entering the RV64 PutUint32 method

  Checked claims:
  * The measured receiver and length permit the method stores at the actual slice pointer.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The method preserves its own link and writes its slice pointer
to the second argument slot, skipping the caller's link. -/
def putSaved (m : Memory) (sp link ptr : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 0) link) (sp + 24) ptr

/-- Only the method link and pointer slots may change. -/
theorem putSaved_frame (link ptr : Word) :
    Scan.Framed m (putSaved m sp link ptr) sp 32 := by
  unfold putSaved
  iterate 2 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- A non-nil receiver and a four-byte slice permit the first byte
store after the guarded prologue. -/
theorem wireTagPut
    (mapped : Mapped btcdRV64PutUint32Base btcdRV64PutUint32 m)
    (ex : TextAccess p btcdRV64PutUint32Base btcdRV64PutUint32.size)
    (safe : DisjointRead sp 32 btcdRV64PutUint32Base btcdRV64PutUint32.size)
    (write : Span p.writable sp 32) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 8) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (obj : r 10 = btcdRV64ZeroBase) (len : r 12 = 4) :
    CheckedArrives p ⟨btcdRV64PutUint32Base, r, m⟩ (fun t =>
      t.pc = btcdRV64PutUint32Base + 58 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 11 = r 11 ∧ t.regs 14 = r 14 ∧ t.mem = putSaved m sp (r 1) (r 11)) := by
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
  intro saved
  rv_block saved
  rw [obj, ite_eq_right (by decide)]
  rv_block saved
  rw [len, ite_eq_right (by decide)]
  exact ⟨_, .refl, rfl, BitVec.add_zero _, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
