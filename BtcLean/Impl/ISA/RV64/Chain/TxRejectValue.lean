import BtcLean.Impl.ISA.RV64.Chain.TxReject

/-!
  # Amounts out of range in Core on RV64

  Checked claims:
  * The rejections for a negative amount, a large amount and a large sum record the reason.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m mid heap : Memory}
  {r u : Nat → Word} {cell : Word}

set_option maxRecDepth 65536 in
/-- The rejection of a negative amount. -/
theorem recorded_negative (h : Rejecting p lib H cell .negative r u m) :
    Leads p lib ⟨TxFault.negative.base, u, m⟩
      (Reached TxFault.negative.tail (TxFaultKnown p lib H cell .negative r m)) := by
  tx_fault .negative 22 23 152 534

set_option maxRecDepth 65536 in
/-- The rejection of a large amount. -/
theorem recorded_large (h : Rejecting p lib H cell .large r u m) :
    Leads p lib ⟨TxFault.large.base, u, m⟩
      (Reached TxFault.large.tail (TxFaultKnown p lib H cell .large r m)) := by
  tx_fault .large 22 23 152 534

set_option maxRecDepth 65536 in
/-- The rejection of a large sum. -/
theorem recorded_total (h : Rejecting p lib H cell .total r u m) :
    Leads p lib ⟨TxFault.total.base, u, m⟩
      (Reached TxFault.total.tail (TxFaultKnown p lib H cell .total r m)) := by
  tx_fault .total 28 29 152 534

end BtcLean.Impl.ISA.RV64.Chain
