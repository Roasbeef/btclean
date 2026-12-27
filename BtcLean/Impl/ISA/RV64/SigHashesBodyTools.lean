import BtcLean.Impl.ISA.RV64.SigHashesCompare
import BtcLean.Impl.ISA.RV64.SigHashesEnter
import BtcLean.Impl.ISA.RV64.SigHashesTools

/-!
  # The tools of newTxSigHashes on RV64

  newTxSigHashes calls the five hash functions, memequal and the allocator of
  the Go runtime.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot

/-- The code and the services of newTxSigHashes. -/
structure BodyTools (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) (e fee most : Nat) : Prop where
  /-- The tools of the five hash functions. -/
  tools : Tools p lib H I start e fee most
  /-- The code of the function. -/
  code : Linked p I start (body, btcdRV64NewTxSigHashesBody)
  /-- The code of memequal. -/
  compares : Compares p I start
  /-- The type of the result. -/
  type : Constant p I start hashesType
  /-- The allocator makes the result. -/
  makes : Allocates p lib H e hashesType 256

end BtcLean.Impl.ISA.RV64.SigHashes
