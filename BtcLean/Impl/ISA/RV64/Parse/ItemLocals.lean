import BtcLean.Impl.ISA.RV64.Parse.RowsLoop

/-!
  # The locals of Core's transaction reader on RV64

  Checked claims:
  * `ItemLocals.copied`: the locals keep their values with their bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

variable {n goal : Nat} {m heap out : Memory} {r : Nat → Word}

/-- The locals of the transaction reader that matter to the loop over the items:
the end of the batch, the number of items, and the locals of the caller, which
keep their values. -/
structure ItemLocals (r : Nat → Word) (n goal : Nat) (m heap : Memory) : Prop where
  /-- The end of the batch. -/
  goal : readLE heap (r 2 - 368#64) 8 = BitVec.ofNat 64 goal
  /-- The number of items. -/
  count : readLE heap (r 2 - 360#64) 8 = BitVec.ofNat 64 n
  /-- The other locals. -/
  same : Copy m heap (r 2 - 344#64) (r 2 - 344#64) 224

/-- The locals keep their values with their bytes. -/
theorem ItemLocals.copied (s : ItemLocals r n goal m heap)
    (same : Copy heap out (r 2 - 368#64) (r 2 - 368#64) 248) : ItemLocals r n goal m out := by
  obtain ⟨one, two, old⟩ := s
  refine ⟨by rv_fact, by rv_fact, copy_trans ?_ old⟩
  have := copy_slice (o := 24) (k := 224) same (by decide)
  rwa [show r 2 - 368#64 + BitVec.ofNat 64 24 = r 2 - 344#64 by bv_omega] at this

end BtcLean.Impl.ISA.RV64.Parse
