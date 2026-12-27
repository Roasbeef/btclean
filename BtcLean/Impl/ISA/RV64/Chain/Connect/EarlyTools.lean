import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock
import BtcLean.Impl.ISA.RV64.Chain.Coins.HaveCoin
import BtcLean.Impl.ISA.RV64.Chain.Connect.BenchLibrary
import BtcLean.Impl.ISA.RV64.Chain.Connect.BestCalls
import BtcLean.Impl.ISA.RV64.Chain.Connect.VectorLimits

/-!
# The functions that `ConnectBlock` calls before its loop

Checked claims: none, this module has a definition only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {V : CoinView p H}

/-- What the code before the loop needs from the functions that it calls. -/
structure EarlyTools (B : BestView V) (lib : Library) (m : Memory) : Prop where
  /-- The allocator. -/
  cover : lib.Covers (heapLibrary H)
  /-- `memmove` and `memcmp`. -/
  moves : lib.Covers (moveLibrary p)
  /-- The functions outside `CheckBlock`, with the hasher. -/
  check : CheckBlock.Cover p lib H
  /-- The clock and the log. -/
  bench : lib.Covers (benchLibrary p)
  /-- `GetBestBlock`. -/
  best : GetsBest B lib m
  /-- `FetchCoin`. -/
  fetch : FetchesCoins V lib m
  /-- The code of the block index. -/
  indexes : Linked p BlockImages.CoreIndexRV64.image m
  /-- The bounds for the sizes of its vectors. -/
  limits : VectorLimits p m

end BtcLean.Impl.ISA.RV64.Chain
