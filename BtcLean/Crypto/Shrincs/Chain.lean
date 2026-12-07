import BtcLean.Crypto.Shrincs.Bytes
/-!
  # Iterated hash chains

  The loop `for j in range(start, stop): node = step(j, node)` shared by
  the reference's `wots_tw_chain_iter` and `wots_c_chain_iter`, written as a
  recursion on the number of steps left. `chainSteps step node start count`
  applies `step start`, `step (start + 1)`, ..., `step (start + count - 1)`
  in that order. Python's `range(start, stop)` is empty when `stop ≤ start`,
  which is `count = stop - start` with truncated subtraction.

  Checked claims:
  - `chainSteps_add`: running `m + n` steps is running `m` steps and then `n`
    more, so a chain iterated from `start` to `mid` and on to `stop` ends where
    one iterated from `start` to `stop` does.
  - `chainSteps_trans`: iterating a chain from `start` to `mid` and on to
    `stop` ends where iterating it from `start` to `stop` does; the WOTS-TW
    and WOTS+C completeness proofs use it.
  - `chainSteps_length`: a chain of length-preserving steps preserves length.
-/

namespace BtcLean.Shrincs

/-- Apply `step j` to `node` for `j = start, start + 1, ..., start + count - 1`,
in that order. -/
def chainSteps (step : Nat → List UInt8 → List UInt8) : (node : List UInt8) →
    (start count : Nat) → List UInt8
  | node, _, 0 => node
  | node, start, count + 1 => chainSteps step (step start node) (start + 1) count

/-- Running `m + n` chain steps from `start` is running `m` steps and then
`n` more from `start + m`. -/
theorem chainSteps_add (step : Nat → List UInt8 → List UInt8) (node : List UInt8)
    (start m n : Nat) :
    chainSteps step node start (m + n) =
      chainSteps step (chainSteps step node start m) (start + m) n := by
  induction m generalizing node start with
  | zero => simp [chainSteps]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [chainSteps]
    rw [ih]; congr 1; omega

/-- Iterating a chain from `start` to `mid` (`mid - start` steps) and then from
`mid` to `stop` ends where iterating it from `start` to `stop` does, for
`start ≤ mid ≤ stop`. -/
theorem chainSteps_trans (step : Nat → List UInt8 → List UInt8) (node : List UInt8)
    {start mid stop : Nat} (h₁ : start ≤ mid) (h₂ : mid ≤ stop) :
    chainSteps step (chainSteps step node start (mid - start)) mid (stop - mid) =
      chainSteps step node start (stop - start) := by
  rw [show stop - start = (mid - start) + (stop - mid) by omega, chainSteps_add,
    show start + (mid - start) = mid by omega]

/-- When every step maps `k`-byte nodes to `k`-byte nodes, a chain started
from a `k`-byte node ends at a `k`-byte node. -/
theorem chainSteps_length (step : Nat → List UInt8 → List UInt8) {k : Nat}
    (hstep : ∀ j node, node.length = k → (step j node).length = k) (node : List UInt8)
    (hnode : node.length = k) (start count : Nat) :
    (chainSteps step node start count).length = k := by
  induction count generalizing node start with
  | zero => simpa [chainSteps]
  | succ c ih => exact ih _ (hstep _ _ hnode) _

end BtcLean.Shrincs
