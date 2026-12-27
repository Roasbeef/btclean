import BtcLean.Impl.ISA.BlockImages.CoreActiveAMD64
import BtcLean.Impl.ISA.RV64.Chain.StringAt
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # Clearing a string of Core on x86-64

  The move assignment of a string takes over the text of another one. The chain activation calls it
  with an empty string to clear the texts of a verdict.

  Checked claims:
  * `leads_stringClear`: the assignment of an empty string leaves an empty string, which keeps its
    block. The other string stays empty.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs d : Word} {m : Memory} {r : Nat → Word} {f : Flags}

set_option maxRecDepth 65536 in
/-- The assignment of the empty string at RSI clears the string at RDI. The text is at `d`. -/
theorem leads_stringClear (host : Host p lib fs) (code : Linked p CoreActiveAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 40#64, 40)) (top : Shown (reads p) 8 (r 4, 8))
    (object : Owned (reads p) (writes p) 8 (r 7, 32))
    (source : Owned (reads p) (writes p) 8 (r 6, 32))
    (one : Apart (r 4 - 40#64, 48) (r 7, 32)) (two : Apart (r 4 - 40#64, 48) (r 6, 32))
    (off : Apart (r 7, 32) (r 6, 32)) (empty : readLE m (r 6) 8 = r 6 + 16#64)
    (none : readLE m (r 6 + 8#64) 8 = 0#64) (value : readLE m (r 7) 8 = d)
    (text : Owned (reads p) (writes p) 1 (d, 1)) (three : Apart (r 4 - 40#64, 48) (d, 1))
    (four : Apart (d, 1) (r 7, 16)) (five : Apart (d, 1) (r 6, 32)) :
    Leads p lib ⟨coreAMD64StringMoveBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64StringMoveBase, r, f, m, fs⟩
        [(r 7 + 8#64, 8), (d, 1), (r 6 + 8#64, 9), (r 4 - 40#64, 40)] fun _ fin =>
          readLE fin (r 7 + 8#64) 8 = 0#64 ∧ readLE fin (r 6 + 8#64) 8 = 0#64) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .stringMove
  have ne : r 7 ≠ r 6 := fun same => by
    refine off (r 7) ?_ ?_
    · rw [Hits, BitVec.sub_self]
      exact Nat.succ_pos 31
    · rw [Hits, same, BitVec.sub_self]
      exact Nat.succ_pos 31
  x_run code' 51 128
  refine leads_branch (fun mine => ?_) fun mine => ?_
  all_goals
    x_run code' 160
    x_run code' 165 224
    rw [ite_eq_right ne]
    x_run code' 189
    x_run code'
    x_run code'
    refine leads_have (fun fin => Changes [(r 7 + 8#64, 8), (d, 1), (r 6 + 8#64, 9),
      (r 4 - 40#64, 40)] m fin) (by region) fun all => ?_
    exact .done ⟨rfl, by x_fact, by x_keeps, rfl, by x_side, all, by x_fact, by x_fact⟩

end BtcLean.Impl.ISA.X86.Chain
