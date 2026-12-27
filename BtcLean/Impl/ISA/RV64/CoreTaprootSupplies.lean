import BtcLean.Impl.ISA.RV64.CoreTaprootCommitting
import BtcLean.Impl.ISA.RV64.CoreTaprootSpending
import BtcLean.Impl.ISA.RV64.CoreTapscriptScan

/-!
  # What a Taproot spend needs from the caller of VerifyScript on RV64

  A spend before Taproot does not use the Schnorr check and the commitment functions. This
  structure lists what the memory and the libraries must have for them.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Script (CheckContext)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open CoreSpend hiding Linked
open CoreTapscript (TapLinked)

/-- The objects, the code and the libraries of a Taproot spend. -/
structure Supplies (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (encode : Point → Vector UInt8 64) (checker : Word) (P : SchnorrPlaces)
    (ctx : CheckContext) (input : TxIn) (out : TxOut) : Prop where
  /-- The comparison of two hashes. -/
  order : lib.Covers (Compare.library p)
  /-- The functions for x-only keys and Schnorr signatures. -/
  cover : lib.Covers (XOnly.library p encode)
  /-- The Schnorr check uses the checker of the call. -/
  same : P.this = checker
  /-- The checker and the hashes of the spent outputs. -/
  spend : Spending p H lib S base P ctx input out
  /-- The commitment functions and their hash prefixes. -/
  tools : Committing p H S base
  /-- The script reader and the test for OP_SUCCESS. -/
  linked : TapLinked p H S base

end BtcLean.Impl.ISA.RV64.CoreTaproot
