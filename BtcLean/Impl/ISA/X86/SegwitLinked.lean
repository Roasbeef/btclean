import BtcLean.Impl.ISA.X86.CallsDeeper
import BtcLean.Impl.ISA.X86.SegwitTools
import BtcLean.Impl.ISA.X86.WireLinked

/-!
  # The BIP143 signature hash of btcd with its writers on x86-64

  The BIP143 hash calls WriteVarBytes and WriteTxOut. Their linked code takes
  the place of a contract. The library then serves only the runtime and the
  SHA-256 digest.

  Checked claims:
  * The linked code and the runtime give everything that the hash needs.
-/

namespace BtcLean.Impl.ISA.X86.SegwitHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The BIP143 hash runs with the linked code of its writers. The callees of the
writers need `d` bytes of stack. -/
theorem Tools.linked {p : Permissions} {lib : Library} {H : GoHeap} {d e cost fee : Nat}
    {I : Word → Prop} {start : Memory} (needs : Wire.Writers p lib H d cost I start)
    (code : ∀ t ∈ SegwitHash.texts, Linked p I start t)
    (driver : ∀ t ∈ HashDriver.texts, Linked p I start t)
    (tables : ∀ t ∈ HashDriver.constants, Constant p I start t)
    (types : ∀ k : GoType, Constant p I start (k.base, k.image)) (makes : GoType.Makes p lib H d)
    (deep : 376 + d ≤ e) (fees : cost ≤ fee) (price : H.charge 8 ≤ fee) :
    Tools p lib H e fee I start where
  user := needs.user
  texts := code
  driver := driver
  tables := tables
  types := types
  makes := makes.deeper (by omega)
  sha := needs.calls.toShaCalls.deeper (by omega) fees
  wire := needs.runs deep price

end BtcLean.Impl.ISA.X86.SegwitHash
