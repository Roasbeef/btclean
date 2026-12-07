import BtcLean.Crypto.Shrincs.Bytes
/-!
  # Iterated hash chains

  The loop `for j in range(start, stop): node = step(j, node)` shared by
  the reference's `wots_tw_chain_iter` and `wots_c_chain_iter`, written as a
  recursion on the number of steps left. `chainSteps step node start count`
  applies `step start`, `step (start + 1)`, ..., `step (start + count - 1)`
  in that order. Python's `range(start, stop)` is empty when `stop ≤ start`,
  which is `count = stop - start` with truncated subtraction.
-/

namespace BtcLean.Shrincs

/-- Apply `step j` to `node` for `j = start, start + 1, ..., start + count - 1`,
in that order. -/
def chainSteps (step : Nat → List UInt8 → List UInt8) : (node : List UInt8) →
    (start count : Nat) → List UInt8
  | node, _, 0 => node
  | node, start, count + 1 => chainSteps step (step start node) (start + 1) count

end BtcLean.Shrincs
