import BtcLean.Impl.ISA.RV64.CallsDeeper
import BtcLean.Impl.ISA.RV64.OpCheckSigCalls
import BtcLean.Impl.ISA.RV64.WireLinked
import BtcLean.Impl.ISA.RV64.WitnessServices

/-!
  # OP_CHECKSIG of a witness script with btcd's own writers on RV64

  The segwit verifier hashes with WriteVarBytes and WriteTxOut. Their linked
  code takes the place of a contract.

  Checked claims:
  * The linked code, the runtime and the secp256k1 package give everything that
    the segwit verifier needs.
  * The library calls that OP_CHECKSIG makes for a legacy script also serve the
    writers.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.WitnessVerify (EcdsaCode)
open BtcLean.Impl.ISA.SpendImages

/-- The writers use the same library calls as the legacy signature hash. -/
theorem Calls.writers {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service}
    {I : Word → Prop} {d cost : Nat} {m : Memory} (calls : Calls p lib H S V E d cost)
    (own : ∀ t ∈ Wire.writerTexts, Linked p I m t) (code : ∀ t ∈ Wire.texts, Linked p I m t)
    (borrow : ∀ t ∈ Wire.borrowTexts, Linked p I m t)
    (defer : ∀ t ∈ Wire.deferTexts, Linked p I m t)
    (byte : Constant p I m (btcdRV64ByteTypeBase, btcdRV64ByteType))
    (cell : Span (fun x => p.readable x ∧ I x) btcdRV64BinarySerializer 8) :
    Wire.Writers p lib H d I m where
  writers := own
  code t mem := code t (List.mem_of_mem_tail mem)
  borrow := borrow
  defer := defer
  pool := calls.pool
  byte := byte
  cell := cell

/-- The segwit verifier runs with the linked code of the writers. The callees of
the writers need `d` bytes of stack. -/
theorem WitnessServices.linked {p : Permissions} {lib : Library} {H : GoHeap} {V : Service}
    {I : Word → Prop} {d e cost fee : Nat} {m : Memory} (needs : Wire.Writers p lib H d I m)
    (calls : ShaWrites p lib H d cost)
    (write : Linked p I m (btcdRV64ShaWriteBase, btcdRV64ShaWrite))
    (code : ∀ t ∈ witnessTexts, Linked p I m t)
    (types : ∀ k : GoType, Constant p I m (k.base, k.image))
    (tables : ∀ t ∈ HashDriver.constants, Constant p I m t) (makes : GoType.Makes p lib H d)
    (checks : SigCache.Checks p lib H V) (given : EcdsaCode p I V m) (deep : d + 344 ≤ e)
    (fees : cost ≤ fee) (price : H.charge 8 ≤ fee) : WitnessServices p lib H V I e fee m where
  texts := code
  types := types
  tables := tables
  makes := makes.deeper (by omega)
  sha := calls.toShaCalls.deeper (by omega) fees
  wire := needs.runs calls write deep price
  checks := checks
  given := given

end BtcLean.Impl.ISA.RV64.OpCheckSig
