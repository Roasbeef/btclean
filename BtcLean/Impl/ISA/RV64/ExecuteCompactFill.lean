import BtcLean.Impl.ISA.RV64.ExecuteCompactBytes

/-!
  # The actual RV64 count writes to the shared buffer

  Checked claims:
  * Both cases reuse the measured capacity check.
  * The real marker and byte stores preserve both writer words and the original link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- After the first unsigned length test, either the short store or
the FD header and two payload stores reach the dynamic method lookup. -/
theorem compactFill
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (safe : DisjointRead (r 14) 8 btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (write : Span p.writable (r 14) 8) (aligned : (r 14).toNat % 8 = 0)
    (cap : r 16 = 8) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase +
      (if (r 13).toNat < 253 then 74 else 120), r, m⟩ (fun t =>
      t.pc = btcdRV64WriteVarIntBufBase + (if (r 13).toNat < 253 then 78 else 148) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.regs 14 = r 14 ∧ t.regs 16 = r 16 ∧ t.mem = compactBytes m (r 14) (r 13)) := by
  have access := Spend.rvSlot (n := 1) (off := 0#64) write aligned
    (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at access
  have first := safe.storeField 0 1 (by decide)
  rw [BitVec.add_zero] at first
  unfold compactBytes
  split
  · rv_block mapped
    exact ⟨access, _, .refl, by repeat' constructor⟩
  rv_block mapped
  refine ⟨access, ?_⟩
  have tag := mapped.afterStore 1 (-3) first
  rv_block tag
  rw [ite_eq_right (by rw [cap]; decide)]
  rv_block tag
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have one := tag.afterStore 1 (r 13) (safe.storeField 1 1 (by decide))
  rv_block one
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
