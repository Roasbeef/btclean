import BtcLean.Impl.ISA.X86.Chain.TxReject

/-!
  # Missing records and large transactions in Core on x86-64

  Checked claims:
  * The rejections for no inputs, no outputs and too many bytes record the reason.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m : Memory}
  {r u : Nat → Word} {fs : Word} {g : Flags}

set_option maxRecDepth 65536 in
/-- The rejection without inputs. -/
theorem recorded_noInputs (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (h : Rejecting p H .noInputs r u m) :
    Leads p lib ⟨faultBase .noInputs, u, g, m, fs⟩
      (Reached (faultTail .noInputs) fs (TxFaultKnown p H .noInputs r m)) := by
  x_tx_fault .noInputs 18 19 136 0x81fb08 0x81fb63 975

set_option maxRecDepth 65536 in
/-- The rejection without outputs. -/
theorem recorded_noOutputs (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (h : Rejecting p H .noOutputs r u m) :
    Leads p lib ⟨faultBase .noOutputs, u, g, m, fs⟩
      (Reached (faultTail .noOutputs) fs (TxFaultKnown p H .noOutputs r m)) := by
  x_tx_fault .noOutputs 19 20 136 0x81fa06 0x81fa5f 975

set_option maxRecDepth 65536 in
/-- The rejection of a large transaction. -/
theorem recorded_oversize (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (h : Rejecting p H .oversize r u m) :
    Leads p lib ⟨faultBase .oversize, u, g, m, fs⟩
      (Reached (faultTail .oversize) fs (TxFaultKnown p H .oversize r m)) := by
  x_tx_fault .oversize 17 18 136 0x81f87b 0x81f8d1 975

end BtcLean.Impl.ISA.X86.Chain
