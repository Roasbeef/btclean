import BtcLean.Impl.ISA.X86.SigHashesCompare
import BtcLean.Impl.ISA.X86.SigHashesEnter
import BtcLean.Impl.ISA.X86.SigHashesTools

/-!
  # The tools of newTxSigHashes on x86-64

  newTxSigHashes calls the five hash functions, memequal and the allocator of
  the Go runtime. The scripts of the spent outputs can be much longer than all
  other parts, so the hash function for these scripts has its own prices.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Taproot

/-- The code and the services of newTxSigHashes. A hashed message has at most `most` bytes, and
each call takes at most `fee` from the heap. For the message with the spent scripts these bounds
are `bulk` and `dear`. -/
structure BodyTools (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) (e fee most dear bulk : Nat) : Prop where
  /-- The tools of the five hash functions. -/
  tools : Tools p lib H I start e fee most
  /-- The tools of the hash function for the spent scripts. -/
  wide : Tools p lib H I start e dear bulk
  /-- The code of the function. -/
  code : Linked p I start (body, btcdAMD64NewTxSigHashesBody)
  /-- The code of memequal. -/
  compares : Compares p I start
  /-- The type of the result. -/
  type : Constant p I start hashesType
  /-- The allocator makes the result. -/
  makes : Allocates p lib H e hashesType 256

end BtcLean.Impl.ISA.X86.SigHashes
