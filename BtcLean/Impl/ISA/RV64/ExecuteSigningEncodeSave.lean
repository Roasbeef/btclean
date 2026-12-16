import BtcLean.Impl.ISA.RV64.ExecuteSigningCallback
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # The signing callback spills its writer arguments

  Checked claims:
  * The checked split-stack test reaches the callback frame.
  * The two saved writer words leave the previous link intact.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The callback stores its return address and both writer words. -/
def encodeSaved (m : Memory) (sp link table ptr : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m sp link) (sp + 80) ptr) (sp + 72) table

/-- The callback passes the stack check and saves its two arguments,
retaining the closure register supplied by the indirect call. -/
theorem encodeSave
    (mapped : Mapped btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc m)
    (ex : TextAccess p btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc.size)
    (safe : DisjointRead sp 88 btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc.size)
    (write : Span p.writable sp 88) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 64) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashFuncBase, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashFuncBase + 36 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 26 = r 26 ∧
      t.mem = encodeSaved m sp (r 1) (r 10) (r 11)) := by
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
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have first := saved.afterStore 8 (r 11) (safe.storeField 80 8 (by decide))
  rv_block first
  simp only [BitVec.reduceAdd, BitVec.add_zero]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
