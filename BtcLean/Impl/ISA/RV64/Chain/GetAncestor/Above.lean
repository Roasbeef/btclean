import BtcLean.Impl.ISA.RV64.Chain.GetAncestor

/-!
  # The search for an ancestor above the tip in Core on RV64

  Checked claims:
  * `leads_noAncestor`: the function returns the null pointer for a height above the tip.
  * `BranchAt.suffix`: the lower part of a branch is a branch.
  * `BranchAt.found`: an entry of the branch is the ancestor at its own height.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide GetAncestor

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {es xs ys : Branch} {e : Word × BlockHeader} {h : Nat}

/-- The lower part of a branch is a branch. -/
theorem BranchAt.suffix (chain : BranchAt p (xs ++ ys) m) : BranchAt p ys m := by
  induction xs with
  | nil => exact chain
  | cons e xs ih => exact ih chain.2

/-- An entry of the branch is the ancestor at its own height. -/
theorem BranchAt.found (chain : BranchAt p es m) (mem : e ∈ es)
    (height : readLE m (e.1 + 24#64) 4 = BitVec.ofNat 64 h) (small : h < 2 ^ 31) :
    h < es.length ∧ (es.below h).tip = e.1 := by
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem mem
  have entry := chain.suffix.1
  have low := entry.small
  have same : ys.length = h := by
    have eq := congrArg BitVec.toNat (entry.height.symm.trans height)
    rwa [toNat_small (by omega), toNat_small (by omega)] at eq
  subst same
  have drop : (xs ++ e :: ys).length - 1 - ys.length = xs.length := by
    rw [List.length_append, List.length_cons]
    omega
  refine ⟨by rw [List.length_append, List.length_cons]; omega, ?_⟩
  rw [Branch.below, drop, List.drop_left]
  rfl

set_option maxRecDepth 65536 in
/-- `GetAncestor` returns the null pointer if the height A1 is above the tip A0. -/
theorem leads_noAncestor (host : Host p lib cell m) (code : Linked p CoreHeaderRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32))
    (chain : BranchAt p es m) (some : es ≠ []) (tip : r 10 = es.tip)
    (target : r 11 = BitVec.ofNat 64 h) (above : es.length ≤ h) (small : h < 2 ^ 31) :
    Leads p lib ⟨coreRV64GetAncestorBase, r, m⟩
      (Returned ⟨coreRV64GetAncestorBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ => q 10 = 0#64) := by
  cases es with
  | nil => exact absurd rfl some
  | cons e rest =>
    have low := chain.1.small
    obtain ⟨shown, fixed⟩ := chain.1.links
    have height := chain.1.height
    have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
    have code' := code .getAncestor
    rw [Branch.tip] at tip
    rw [List.length_cons] at above
    rv_run code' 38 170
    rw [narrow_ofNat, signed_small low]
    refine leads_branch (fun _ => ?_) fun no => ?_
    · rv_run code'
      rv_run code'
      rv_return
    · rw [toInt_small (by omega), toInt_small (by omega)] at no
      omega

end BtcLean.Impl.ISA.RV64.Chain
