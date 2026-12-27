import BtcLean.Impl.ISA.BlockImages.CoreActiveRV64
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.StringAt

/-!
  # Clearing a string of Core on RV64

  The move assignment of a string takes over the text of another one. The chain activation calls it
  with an empty string to clear the texts of a verdict.

  Checked claims:
  * `leads_stringClear`: the assignment of an empty string leaves an empty string, which keeps its
    block. The other string stays empty.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell d : Word} {m : Memory}
  {r : Nat → Word} {n : Nat} {bs : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The assignment of the empty string at A1 clears the string at A0. The text is at `d`. -/
theorem leads_stringClear (host : Host p lib cell m) (code : Linked p CoreActiveRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 48#64, 48))
    (object : Owned p.readable p.writable 8 (r 10, 32))
    (source : Owned p.readable p.writable 8 (r 11, 32))
    (one : Apart (r 2 - 48#64, 48) (r 10, 32)) (two : Apart (r 2 - 48#64, 48) (r 11, 32))
    (off : Apart (r 10, 32) (r 11, 32)) (empty : readLE m (r 11) 8 = r 11 + 16#64)
    (none : readLE m (r 11 + 8#64) 8 = 0#64) (value : readLE m (r 10) 8 = d)
    (text : Owned p.readable p.writable 1 (d, 1)) (three : Apart (r 2 - 48#64, 48) (d, 1))
    (four : Apart (d, 1) (r 10, 16)) (five : Apart (d, 1) (r 11, 32)) :
    Leads p lib ⟨coreRV64StringMoveBase, r, m⟩
      (Returned ⟨coreRV64StringMoveBase, r, m⟩
        [(r 10 + 8#64, 8), (d, 1), (r 11 + 8#64, 9), (r 2 - 48#64, 48)] fun _ fin =>
          readLE fin (r 10 + 8#64) 8 = 0#64 ∧ readLE fin (r 11 + 8#64) 8 = 0#64) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .stringMove
  have ne : r 10 ≠ r 11 := fun same => by
    refine off (r 10) ?_ ?_
    · rw [Hits, BitVec.sub_self]
      exact Nat.succ_pos 31
    · rw [Hits, same, BitVec.sub_self]
      exact Nat.succ_pos 31
  rv_run code'
  refine leads_branch (fun mine => ?_) fun mine => ?_
  all_goals
    rv_run code'
    rv_run code'
    rw [ite_eq_right ne]
    rv_run code'
    rv_run code'
    rv_run code'
    exact leads_back link rfl (by rv_fact) (by rv_keeps) (by region) ⟨by rv_fact, by rv_fact⟩

end BtcLean.Impl.ISA.RV64.Chain
