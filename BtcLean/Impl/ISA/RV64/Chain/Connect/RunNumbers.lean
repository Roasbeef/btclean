import BtcLean.Impl.ISA.RV64.Chain.Connect.Places

/-!
# The numbers of the loop of `ConnectBlock`

The function adds up the fees and the cost of the signature operations in its frame.

Checked claims:

* `RunNumbers.copied`: the numbers after a step that keeps their part of the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {r : Nat → Word} {i cost fees : Nat} {heap out : Memory}

/-- The numbers of the loop in the frame. -/
structure RunNumbers (r : Nat → Word) (i cost fees : Nat) (heap : Memory) : Prop where
  /-- The index. -/
  index : readLE heap (r 2 - 3104#64) 8 = BitVec.ofNat 64 i
  /-- The cost of the signature operations so far. -/
  cost : readLE heap (r 2 - 3072#64) 8 = BitVec.ofNat 64 cost
  /-- The fees so far. -/
  fees : readLE heap (r 2 - 2992#64) 8 = BitVec.ofNat 64 fees

/-- The numbers after a step that keeps their part of the frame. -/
theorem RunNumbers.copied (h : RunNumbers r i cost fees heap)
    (frame : ∀ q ∈ connectVaried r, Copy heap out q.1 q.1 q.2) : RunNumbers r i cost fees out :=
  ⟨(read_copied (frame (r 2 - 3104#64, 8) (by simp [connectVaried]))).trans h.index,
    (read_copied (frame (r 2 - 3072#64, 8) (by simp [connectVaried]))).trans h.cost,
    (read_copied (frame (r 2 - 2992#64, 8) (by simp [connectVaried]))).trans h.fees⟩

end BtcLean.Impl.ISA.RV64.Chain
