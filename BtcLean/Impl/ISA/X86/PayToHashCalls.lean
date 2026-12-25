import BtcLean.Impl.ISA.X86.GoBoxes
import BtcLean.Impl.ISA.X86.GoCompares
import BtcLean.Impl.ISA.X86.GoMakes
import BtcLean.Impl.ISA.X86.GoSlices
import BtcLean.Impl.ISA.X86.PayToHashConcat
import BtcLean.Impl.ISA.X86.PayToHashDigest
import BtcLean.Impl.ISA.X86.PayToHashGrow

/-!
  # The library calls of a P2SH spend on x86-64

  The proof covers the instructions of the txscript package. This module lists
  the calls that remain outside the signature check: the Go runtime and
  HASH160.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The contracts of the remaining calls. Every call may use `d` bytes of
stack, and a hash may take `fee` from the heap. -/
structure Calls (p : Permissions) (lib : Library) (H : GoHeap) (d fee : Nat) : Prop where
  /-- The runtime allocates arrays. -/
  makes : GoType.Makes p lib H d
  /-- The runtime allocates slices. -/
  slices : Slices p lib H d
  /-- The runtime compares bytes. -/
  compares : Compares p lib H
  /-- The runtime converts a script error to an interface. -/
  boxes : Boxes p lib H d
  /-- The runtime joins strings. -/
  concats : Concats p lib H d
  /-- The runtime appends to the list of scripts. -/
  grows : Grows p lib H d
  /-- The hash of the package scriptcrypto. -/
  hashes : Hashes160 p lib H d fee

end BtcLean.Impl.ISA.X86.PayToHash
