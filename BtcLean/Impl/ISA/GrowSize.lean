import BtcLean.Impl.ISA.GoHeap

/-!
  # The size of a Go array of bytes that grew

  The Go allocator rounds the size of an array up. The proofs about bytes.Buffer
  keep the new size open within this bound.

  Checked claims:
  * The bound covers the request, and a larger request has a larger bound.
-/

namespace BtcLean.Impl.ISA

/-- The largest array that growslice returns for a request of `n` bytes. The
allocator rounds up to a size class, or to a page for a large array. Two size classes differ by
at most 4,096 bytes, and a page has 8,192 bytes. -/
def rounded (n : Nat) : Nat := n + 8192

/-- The bound covers the request. -/
theorem le_rounded (n : Nat) : n ≤ rounded n := by
  unfold rounded
  omega

/-- A larger request has a larger bound. -/
theorem rounded_mono {a b : Nat} (le : a ≤ b) : rounded a ≤ rounded b := by
  unfold rounded
  omega

end BtcLean.Impl.ISA
