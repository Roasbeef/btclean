import BtcLean.Impl.ISA.RV64.CallsDeeper
import BtcLean.Impl.ISA.RV64.SegwitTools
import BtcLean.Impl.ISA.RV64.WireLinked

/-!
  # The BIP143 signature hash of btcd with its writers on RV64

  The BIP143 hash calls WriteVarBytes and WriteTxOut. Their linked code takes
  the place of a contract. The library then serves only the runtime and the
  SHA-256 digest.

  Checked claims:
  * The linked code and the runtime give everything that the hash needs.
-/

namespace BtcLean.Impl.ISA.RV64.SegwitHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages

/-- The BIP143 hash runs with the linked code of its writers. The callees of the
writers need `d` bytes of stack. -/
theorem Tools.linked {p : Permissions} {lib : Library} {H : GoHeap} {d e cost fee : Nat}
    {I : Word → Prop} {start : Memory} (needs : Wire.Writers p lib H d I start)
    (calls : ShaWrites p lib H d cost)
    (write : Linked p I start (btcdRV64ShaWriteBase, btcdRV64ShaWrite))
    (code : ∀ t ∈ SegwitHash.texts, Linked p I start t)
    (driver : ∀ t ∈ HashDriver.texts, Linked p I start t)
    (tables : ∀ t ∈ HashDriver.constants, Constant p I start t)
    (types : ∀ k : GoType, Constant p I start (k.base, k.image)) (makes : GoType.Makes p lib H d)
    (deep : d + 344 ≤ e) (fees : cost ≤ fee) (price : H.charge 8 ≤ fee) :
    Tools p lib H e fee I start where
  texts := code
  driver := driver
  tables := tables
  types := types
  makes := makes.deeper (by omega)
  sha := calls.toShaCalls.deeper (by omega) fees
  wire := needs.runs calls write deep price

end BtcLean.Impl.ISA.RV64.SegwitHash
