import BtcLean.Impl.ISA.BlockImages.CoreRejectRV64
import BtcLean.Impl.ISA.RV64.Chain.StringDispose

/-!
# The vector of script checks is destroyed

`ConnectBlock` gives `CheckInputScripts` a vector for the checks. With no thread for scripts the
vector stays empty, and then its destructor only returns.

Checked claims:

* `leads_checksDrop`: for an empty vector the destructor changes its own frame only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m : Memory} {r : Nat → Word}
  {cell : Word}

set_option maxRecDepth 65536 in
/-- The destructor of an empty vector of script checks. -/
theorem leads_checksDrop (host : Host p lib cell m)
    (code : Loaded p (CoreRejectRV64.image .checksDrop) m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 64#64, 64))
    (taken : H.Owned m (r 2 - 64#64) 64) (object : Shown p.readable 8 (r 10, 16))
    (first : readLE m (r 10) 8 = 0#64) (last : readLE m (r 10 + 8#64) 8 = 0#64)
    (gap : Apart (r 2 - 64#64, 64) (r 10, 16)) :
    Leads p lib ⟨coreRV64ChecksDropBase, r, m⟩
      (Handed H ⟨coreRV64ChecksDropBase, r, m⟩ [(r 2 - 64#64, 64)]
        fun _ heap => Since H [] [(r 2 - 64#64, 64)] 0 m heap) := by
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  change Loaded p ⟨coreRV64ChecksDropBase, coreRV64ChecksDrop⟩ m at code
  have code' := code
  rv_run code'
  rv_run code'
  rv_run code'
  rv_run code'
  refine handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) ?_ ?_
  · exact .changes (by region) (by simpa using taken)
  · exact .changes (by region) (by simpa using taken)

end BtcLean.Impl.ISA.RV64.Chain
