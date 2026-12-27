import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet

/-!
  # More about the state of a Go function on RV64

  A callee can use less of the heap than its limit. Then the caller may use more.
  A function can also put some of its ranges aside while other calls run.

  Checked claims:

  * `Now.credit`: the function may use what a callee left.
  * `Now.aside`: some ranges of the function are a pool for the next calls.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k k' : Nat}
  {w l l' hs new : List (Word × Nat)} {m : Memory}

/-- If the heap has more room than planned, a function may take more. -/
theorem Now.credit (h : Now G S A sp depth w l new k m)
    (room : G.heap.room A.mem + k' ≤ G.heap.room m + A.cost) : Now G S A sp depth w l new k' m :=
  { h with room := room }

/-- Some ranges of the function are a pool for the next calls. -/
theorem Now.aside (h : Now G S A sp depth w l new k m)
    (one : Covered hs w) (two : Covered hs l) (away : ∀ r ∈ hs, Away r l') :
    Pool G S A sp l' hs m where
  able r mem := by obtain ⟨q, at_, part⟩ := one r mem; exact (h.able q at_).part part
  held r mem := by obtain ⟨q, at_, part⟩ := two r mem; exact (h.held q at_).part part
  mine r mem x hit := by
    obtain ⟨q, at_, part⟩ := one r mem
    exact h.mine q at_ x (part x hit)
  away := away

end BtcLean.Impl.ISA.RV64.Go
