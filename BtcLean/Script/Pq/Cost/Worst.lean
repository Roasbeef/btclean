/-!
  # The answer to the attacker's problem

  What the search for the slowest block returns (`Attack`).
-/

namespace BtcLean.Script.Pq.Cost

/-- A solution of the attacker's linear program: the time per weight unit of
the block, and the share of the block's weight each fragment takes. -/
structure Worst where
  /-- Picoseconds per weight unit of the block. -/
  rate : Rat
  /-- The fragments used and how often each is repeated per weight unit. -/
  mix : List (String × Rat)

end BtcLean.Script.Pq.Cost
