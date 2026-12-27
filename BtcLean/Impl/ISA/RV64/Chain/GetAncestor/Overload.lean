import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.GetAncestor.Above

/-!
  # The second entry point of the search for an ancestor in Core on RV64

  C++ has a second function `GetAncestor` for entries that the program may change. It checks
  its stack guard and jumps to the first function.

  Checked claims:
  * `leads_ancestorOf`: the function returns the entry of the branch at the wanted height, or
    the null pointer for a height above the tip.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide GetAncestor

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {es : Branch} {h : Nat}

set_option maxRecDepth 65536 in
/-- The second `GetAncestor` returns the entry at the height A1 of the branch with the tip A0,
or the null pointer if the height is above the tip. -/
theorem leads_ancestorOf (host : Host p lib cell m) (code : Linked p CoreHeaderRV64.image m)
    (codes : Linked p CoreIndexRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32)) (chain : BranchAt p es m)
    (some : es ≠ []) (tip : r 10 = es.tip) (target : r 11 = BitVec.ofNat 64 h)
    (small : h < 2 ^ 31) :
    Leads p lib ⟨coreRV64AncestorOfBase, r, m⟩
      (Returned ⟨coreRV64AncestorOfBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        q 10 = if h < es.length then (es.below h).tip else 0#64) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := codes .ancestorOf
  by_cases lt : h < es.length
  · rw [ite_eq_left lt]
    rv_run code'
    rv_run code'
    rv_call (leads_getAncestor (es := es) (h := h) (cell := cell)) with q out changes found
    exact leads_tail rfl (by rv_fact) (by rv_keeps) (by region) found
  · rw [ite_eq_right lt]
    rv_run code'
    rv_run code'
    rv_call (leads_noAncestor (es := es) (h := h) (cell := cell) (above := not_lt.mp lt))
      with q out changes found
    exact leads_tail rfl (by rv_fact) (by rv_keeps) (by region) found

end BtcLean.Impl.ISA.RV64.Chain
