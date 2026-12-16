import BtcLean.Impl.ISA.RV64.ExecuteCompactWideBytes
import BtcLean.Impl.ISA.RV64.ExecuteCompactWideTest

/-!
  # The RV64 wide count stores

  Checked claims:
  * The FE marker store precedes the capacity comparison.
  * The four payload bytes are the original low word.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

private theorem wideFirst (m : Memory) (base value : Word) :
    storeLE 1 m base value = storeLE 1 m base ((value.truncate 32).signExtend 64) := by
  funext a
  simp only [storeLE]
  split
  next h =>
    have eq : (a - base).toNat = 0 := by omega
    simp only [eq]
    bv_decide
  rfl

/-- With capacity eight, the marker and the four shifted byte stores
reach the lookup of the live interface method. -/
theorem compactWideFill
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (safe : DisjointRead (r 14) 8 btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (write : Span p.writable (r 14) 8) (aligned : (r 14).toNat % 8 = 0)
    (cap : r 16 = 8) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase + 192, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteVarIntBufBase + 232 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.regs 14 = r 14 ∧ t.regs 16 = r 16 ∧ t.mem = compactFE m (r 14) (r 13)) := by
  have access := Spend.rvSlot (n := 1) (off := 0#64) write aligned
    (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at access
  have first := safe.storeField 0 1 (by decide)
  rw [BitVec.add_zero] at first
  rv_block mapped
  refine ⟨access, ?_⟩
  have tag := mapped.afterStore 1 (-2) first
  rv_block tag
  rw [ite_eq_right (by rw [cap]; decide)]
  rv_block tag
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have one := tag.afterStore 1 (r 13) (safe.storeField 1 1 (by decide))
  rv_block one
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have two := one.afterStore 1 (((r 13).truncate 32 >>> 8).signExtend 64)
    (safe.storeField 2 1 (by decide))
  rv_block two
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have three := two.afterStore 1 (((r 13).truncate 32 >>> 16).signExtend 64)
    (safe.storeField 3 1 (by decide))
  rv_block three
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), _, .refl, ?_⟩
  simp only [compactFE, versionBytes, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [wideFirst _ _ (r 13)]
  rfl

end BtcLean.Impl.ISA.RV64.Execute
