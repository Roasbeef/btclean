import BtcLean.Impl.ISA.RV64.ExecuteWireDeferReturn

/-!
  # The RV64 release closure enters its private frame

  Checked claims:
  * Both stores of the measured incoming link coincide after the checked stack test.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The non-growing release helper allocates 48 bytes, saves its
incoming link twice in the same slot and preserves the closure. -/
theorem wireDeferStart
    (mapped : Mapped btcdRV64TxEncodeDeferBase btcdRV64TxEncodeDefer m)
    (ex : TextAccess p btcdRV64TxEncodeDeferBase btcdRV64TxEncodeDefer.size)
    (safe : DisjointRead sp 48 btcdRV64TxEncodeDeferBase btcdRV64TxEncodeDefer.size)
    (write : Span p.writable sp 48) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 48) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) :
    CheckedArrives p ⟨btcdRV64TxEncodeDeferBase, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeDeferBase + 24 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 26 = r 26 ∧ t.mem = storeLE 8 m (sp + 0) (r 1)) := by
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
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, by simp only [store64, BitVec.add_zero]⟩

end BtcLean.Impl.ISA.RV64.Execute
