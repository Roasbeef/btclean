import BtcLean.Impl.ISA.BlockImages.CoreConnectAMD64
import BtcLean.Impl.ISA.X86.Chain.TxScan

/-!
# The coinbase tests of the functions that count signature operations on x86-64

Checked claims:

* `hashScan`: the search for a nonzero byte in the hash of the first input inside
  `GetP2SHSigOpCount`.
* `costScan`: the same search inside `GetTransactionSigOpCost`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (zeros_four)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {b fs : Word} {g : Flags} {i : Nat}
  {u q : Nat → Word} {heap : Memory}

set_option maxRecDepth 65536 in
/-- One round of the search in `GetP2SHSigOpCount`. -/
theorem hashScanRound (now : TxScanning p CoreConnectAMD64.image 1 b i u q heap) :
    Leads p lib ⟨coreAMD64GetP2SHSigOpCountBase + 251#64, q, g, heap, fs⟩
      (TxScanStep p CoreConnectAMD64.image 1 (coreAMD64GetP2SHSigOpCountBase + 251#64)
        (coreAMD64GetP2SHSigOpCountBase + 265#64) (coreAMD64GetP2SHSigOpCountBase + 69#64)
        b fs i u heap) := by
  scan_round .getP2SHSigOpCount 1 251 256 69 265

set_option maxRecDepth 65536 in
/-- One round of the search in `GetTransactionSigOpCost`. -/
theorem costScanRound (now : TxScanning p CoreConnectAMD64.image 1 b i u q heap) :
    Leads p lib ⟨coreAMD64GetTransactionSigOpCostBase + 331#64, q, g, heap, fs⟩
      (TxScanStep p CoreConnectAMD64.image 1 (coreAMD64GetTransactionSigOpCostBase + 331#64)
        (coreAMD64GetTransactionSigOpCostBase + 345#64)
        (coreAMD64GetTransactionSigOpCostBase + 81#64) b fs i u heap) := by
  scan_round .getTransactionSigOpCost 1 331 336 81 345

/-- The search in `GetP2SHSigOpCount`. -/
theorem hashScan (code : Linked p CoreConnectAMD64.image heap) (shown : Shown (reads p) 8 (b, 104))
    (u1 : u 1 = b + 32#64) (u0 : u 0 = b) :
    Leads p lib ⟨coreAMD64GetP2SHSigOpCountBase + 251#64, u, g, heap, fs⟩
      (TxScanned (coreAMD64GetP2SHSigOpCountBase + 265#64)
        (coreAMD64GetP2SHSigOpCountBase + 69#64) b fs u heap) :=
  txScan (fun _ _ _ now => hashScanRound now) (i := 0) (k := 8) rfl
    ⟨code, shown, by decide, u1, u0.trans (BitVec.add_zero b).symm, fun _ _ => rfl,
      fun _ no => absurd no (Nat.not_lt_zero _)⟩

/-- The search in `GetTransactionSigOpCost`. -/
theorem costScan (code : Linked p CoreConnectAMD64.image heap) (shown : Shown (reads p) 8 (b, 104))
    (u1 : u 1 = b + 32#64) (u0 : u 0 = b) :
    Leads p lib ⟨coreAMD64GetTransactionSigOpCostBase + 331#64, u, g, heap, fs⟩
      (TxScanned (coreAMD64GetTransactionSigOpCostBase + 345#64)
        (coreAMD64GetTransactionSigOpCostBase + 81#64) b fs u heap) :=
  txScan (fun _ _ _ now => costScanRound now) (i := 0) (k := 8) rfl
    ⟨code, shown, by decide, u1, u0.trans (BitVec.add_zero b).symm, fun _ _ => rfl,
      fun _ no => absurd no (Nat.not_lt_zero _)⟩

end BtcLean.Impl.ISA.X86.Chain
