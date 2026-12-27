import BtcLean.Impl.ISA.RV64.Chain.TxReject

/-!
  # Missing records and large transactions in Core on RV64

  Checked claims:
  * The rejections for no inputs, no outputs and too many bytes record the reason.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m mid heap : Memory}
  {r u : Nat → Word} {cell : Word}

set_option maxRecDepth 65536 in
/-- The rejection without inputs. -/
theorem recorded_noInputs (h : Rejecting p lib H cell .noInputs r u m) :
    Leads p lib ⟨TxFault.noInputs.base, u, m⟩
      (Reached TxFault.noInputs.tail (TxFaultKnown p lib H cell .noInputs r m)) := by
  tx_fault .noInputs 18 19 152 534

set_option maxRecDepth 65536 in
/-- The rejection without outputs. -/
theorem recorded_noOutputs (h : Rejecting p lib H cell .noOutputs r u m) :
    Leads p lib ⟨TxFault.noOutputs.base, u, m⟩
      (Reached TxFault.noOutputs.tail (TxFaultKnown p lib H cell .noOutputs r m)) := by
  tx_fault .noOutputs 19 20 152 534

set_option maxRecDepth 65536 in
/-- The rejection of a large transaction. -/
theorem recorded_oversize (h : Rejecting p lib H cell .oversize r u m) :
    Leads p lib ⟨TxFault.oversize.base, u, m⟩
      (Reached TxFault.oversize.tail (TxFaultKnown p lib H cell .oversize r m)) := by
  tx_fault .oversize 17 18 152 534

end BtcLean.Impl.ISA.RV64.Chain
