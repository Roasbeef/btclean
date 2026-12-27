import BtcLean.Impl.ISA.RV64.Chain.Tip.ChunkWalk

/-!
  # A coin view without its coins in Core on RV64

  The destructor of a coin view first removes the hash table with the coins. What remains is a mark
  for the ring of changed coins, and the memory pool with its chunks. Compiled code returns them
  behind the call.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The object at `v` is a coin view without coins. Its pool has the chunks `cs`. -/
structure ViewShell (p : Permissions) (H : Heap (Data p)) (v : Word)
    (cs : List (Word × (Word × Nat))) (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (v, 456)
  /-- No coin is in the ring of changed coins: the mark leads back to itself. -/
  back : readLE m (v + 296#64) 8 = v + 256#64
  /-- The same holds in the other direction. -/
  next : readLE m (v + 304#64) 8 = v + 256#64
  /-- The script in the mark has no block. -/
  script : readLE m (v + 356#64) 4 = 0#64
  /-- The list of the chunks. -/
  walk : ChunkWalk p H m (v + 64#64) (readLE m (v + 64#64) 8) cs
  /-- The chunks. -/
  chunks : ∀ c ∈ cs, H.block m c.2.1 c.2.2 ∧ 0 < c.2.2 ∧ c.2.1 ≠ 0#64
  /-- The parts do not overlap. -/
  apart : ((v, 456) :: chunkParts cs).Pairwise Apart

end BtcLean.Impl.ISA.RV64.Chain
