import BtcLean.Impl.ISA.X86.Chain.TxReject

/-!
  # Amounts that a transaction may not have in Core on x86-64

  Checked claims:
  * The rejections for negative amounts, large amounts and a large sum record the reason.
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
/-- The rejection of a negative amount. -/
theorem recorded_negative (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (h : Rejecting p H .negative r u m) :
    Leads p lib ⟨faultBase .negative, u, g, m, fs⟩
      (Reached (faultTail .negative) fs (TxFaultKnown p H .negative r m)) := by
  x_tx_fault .negative 22 23 136 0x81f948 0x81f9a8 975

set_option maxRecDepth 65536 in
/-- The rejection of a large amount. -/
theorem recorded_large (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (h : Rejecting p H .large r u m) :
    Leads p lib ⟨faultBase .large, u, g, m, fs⟩
      (Reached (faultTail .large) fs (TxFaultKnown p H .large r m)) := by
  x_tx_fault .large 22 23 136 0x81fccf 0x81fd2f 975

set_option maxRecDepth 65536 in
/-- The rejection of a large sum. -/
theorem recorded_total (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (h : Rejecting p H .total r u m) :
    Leads p lib ⟨faultBase .total, u, g, m, fs⟩
      (Reached (faultTail .total) fs (TxFaultKnown p H .total r m)) := by
  x_tx_fault .total 28 29 136 0x81fd72 0x81fdd0 975

end BtcLean.Impl.ISA.X86.Chain
