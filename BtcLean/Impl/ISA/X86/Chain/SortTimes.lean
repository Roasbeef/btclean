import BtcLean.Impl.ISA.BlockImages.CoreConnectAMD64
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The first stage of `std::sort` on x86-64

  `std::sort` splits long arrays and leaves parts of at most 16 elements for
  an insertion sort. The median of block times has at most eleven elements.
  The first stage then does nothing. The compiler made one copy of the
  function for every source file. Block validation uses two of them.

  Checked claims:
  * `leads_sortTimes`, `leads_sortMedianTimes`: for at most 128 bytes the
    functions return and leave the array unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}

/-- Run one of the two copies. -/
local macro "sort_short " host:ident code:ident label:term:max small:ident : tactic => `(tactic|
  (obtain ⟨guard, guardFixed, keep, _, _⟩ := $host
   have code' := $code $label
   x_run code'
   refine leads_branch (fun _ => ?_) fun no => absurd $small no
   x_run code'
   x_run code'
   x_return))

set_option maxRecDepth 65536 in
/-- The copy that `SequenceLocks` calls. The array lies between RDI and RSI. -/
theorem leads_sortTimes (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 8 (r 4 - 56#64, 56)) (top : Shown (reads p) 8 (r 4, 8))
    (small : (r 6 - r 7).toInt ≤ (128#64).toInt) :
    Leads p lib ⟨coreAMD64SortTimesBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64SortTimesBase, r, f, m, fs⟩ [(r 4 - 56#64, 56)]
        fun _ _ => True) := by
  sort_short host code (.sortTimes) small

set_option maxRecDepth 65536 in
/-- The copy that `GetMedianTimePast` calls. -/
theorem leads_sortMedianTimes (host : Host p lib fs)
    (code : Linked p CoreConnectAMD64.image m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 8 (r 4 - 56#64, 56))
    (top : Shown (reads p) 8 (r 4, 8)) (small : (r 6 - r 7).toInt ≤ (128#64).toInt) :
    Leads p lib ⟨coreAMD64SortMedianTimesBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64SortMedianTimesBase, r, f, m, fs⟩ [(r 4 - 56#64, 56)]
        fun _ _ => True) := by
  sort_short host code (.sortMedianTimes) small

end BtcLean.Impl.ISA.X86.Chain
