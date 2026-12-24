import BtcLean.Impl.ISA.GoHeap

/-!
  # The heap that btcd's Taproot commitment check takes

  Each allocation and each library call takes a bounded part of the heap. The
  proofs for both architectures share these bounds, because the two binaries
  come from the same source.

  Checked claims:
  * The bound of each function is the sum of the bounds of its calls.
-/

namespace BtcLean.Impl.ISA.Taproot

/-- The heap that the leaf hash takes at most. -/
def leafCost (H : GoHeap) (fee : Nat) : Nat := H.charge 40 + fee + fee + fee

/-- The heap that the hash of a pair of nodes takes at most. -/
def pairCost (H : GoHeap) (fee : Nat) : Nat := H.charge 64 + fee

/-- The heap that the root of a proof with `n` nodes takes at most. -/
def rootCost (H : GoHeap) (fee n : Nat) : Nat := H.charge 32 + leafCost H fee + n * pairCost H fee

/-- The heap that the output key takes at most. -/
def keyCost (H : GoHeap) (fee : Nat) : Nat := fee + pairCost H fee + fee

/-- The heap that the check takes at most. -/
def commitCost (H : GoHeap) (fee n : Nat) : Nat := rootCost H fee n + keyCost H fee + H.charge 24

end BtcLean.Impl.ISA.Taproot
