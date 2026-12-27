import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
  # The first stage of `std::sort` on RV64

  `std::sort` splits long arrays and leaves parts of at most 16 elements for
  an insertion sort. The median of block times has at most eleven elements.
  The first stage then does nothing. The compiler made one copy of the
  function for every source file. Block validation uses two of them.

  Checked claims:
  * `leads_sortTimes`, `leads_sortMedianTimes`: for at most 128 bytes the
    functions return and leave the array unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}

/-- Run one of the two copies. -/
local macro "sort_short " host:ident code:ident label:term:max small:ident : tactic => `(tactic|
  (obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := $host
   have code' := $code $label
   rv_run code'
   refine leads_branch (fun _ => ?_) fun no => absurd $small no
   rv_run code'
   rv_run code'
   rv_return))

set_option maxRecDepth 65536 in
/-- The copy that `SequenceLocks` calls. The array lies between A0 and A1. -/
theorem leads_sortTimes (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 8 (r 2 - 80#64, 80))
    (small : (r 11 - r 10).toInt ≤ (128#64).toInt) :
    Leads p lib ⟨coreRV64SortTimesBase, r, m⟩
      (Returned ⟨coreRV64SortTimesBase, r, m⟩ [(r 2 - 80#64, 80)] fun _ _ => True) := by
  sort_short host code (.sortTimes) small

set_option maxRecDepth 65536 in
/-- The copy that `GetMedianTimePast` calls. -/
theorem leads_sortMedianTimes (host : Host p lib cell m)
    (code : Linked p CoreConnectRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 80#64, 80))
    (small : (r 11 - r 10).toInt ≤ (128#64).toInt) :
    Leads p lib ⟨coreRV64SortMedianTimesBase, r, m⟩
      (Returned ⟨coreRV64SortMedianTimesBase, r, m⟩ [(r 2 - 80#64, 80)] fun _ _ => True) := by
  sort_short host code (.sortMedianTimes) small

end BtcLean.Impl.ISA.RV64.Chain
