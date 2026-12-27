import BtcLean.Impl.ISA.BlockImages.CoreIndexAMD64
import BtcLean.Impl.ISA.X86.Chain.GetAncestor
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The ancestor of an entry that the caller may write in Core on x86-64

  C++ has two versions of `CBlockIndex::GetAncestor`. The one for an entry that the caller may
  write jumps to the other one.

  Checked claims:
  * `leads_entryAncestor`: the function returns the entry of the branch at the wanted height, or
    null if the height is above the entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch BranchAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {es : Branch} {h : Nat}

set_option maxRecDepth 65536 in
/-- `CBlockIndex::GetAncestor` for the entry at RDI and the height in ESI. -/
theorem leads_entryAncestor (host : Host p lib fs) (code : Linked p CoreIndexAMD64.image m)
    (header : Linked p CoreHeaderAMD64.image m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24))
    (top : Shown (reads p) 8 (r 4, 8)) (chain : BranchAt (user p) es m) (some : es ≠ [])
    (tip : r 7 = es.tip) (target : (r 6).setWidth 32 = BitVec.ofNat 32 h) (low : h < 2 ^ 31) :
    Leads p lib ⟨coreAMD64EntryAncestorBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64EntryAncestorBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        q 0 = if h < es.length then (es.below h).tip else 0#64) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .entryAncestor
  x_run code'
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 24#64, 24)] m e ∧
    BranchAt (user p) es e ∧ Linked p CoreHeaderAMD64.image e) ⟨by region, chain, header⟩ ?_
  clear code' chain header
  rintro e ⟨stores, chain, header⟩
  have back : readLE e (r 4) 8 = readLE m (r 4) 8 := by x_fact
  refine leads_tail (qs := [(r 4 - 24#64, 24)]) (out' := fun q _ => q 0 =
    if h < es.length then (es.below h).tip else 0#64) ?_ ?_ ?_ (by x_keeps)
    (fun _ last => stores.trans last) fun _ _ _ out => out
  · by_cases lt : h < es.length
    · simp only [ite_eq_left lt]
      refine leads_getAncestor host header ?_ ?_ ?_ ?_ chain ?_ ?_ lt
      all_goals x_side
    · simp only [ite_eq_right lt]
      refine leads_ancestorAbove host header ?_ ?_ ?_ ?_ chain some ?_ ?_ (Nat.le_of_not_lt lt) low
      all_goals x_side
  · x_fact
  · x_fact

end BtcLean.Impl.ISA.X86.Chain
