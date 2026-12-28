import BtcLean.Consensus.Pow.Params
import BtcLean.Impl.ISA.RV64.Chain.Go.BigAt

/-!
  # The difficulty parameters of a network in btcd

  The structure chaincfg.Params has the parameters of a network. It counts time
  in nanoseconds. The consensus model counts it in seconds.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus

/-- A flag of Go. -/
def flagWord (b : Bool) : Word := if b then 1#64 else 0#64

/-- The object at `a` has the difficulty parameters `p`. -/
structure ParamsAt (G : Program) (S : Given) (a : Word) (p : PowParams) : Prop where
  /-- The fields can be read. -/
  shown : Shown G.p.readable 8 (a + 104#64, 88)
  /-- No function changes them. -/
  own : Within S.I (a + 104#64, 88)
  /-- The largest target. -/
  limit : ∃ d len cap, BigAt G S (readLE S.start (a + 104#64) 8) d len cap p.powLimit
  /-- Its encoding. -/
  bits : readLE S.start (a + 112#64) 4 = BitVec.ofNat 64 p.powLimitCompact.toNat
  /-- Whether the difficulty never changes. -/
  fixed : readLE S.start (a + 116#64) 1 = flagWord p.noRetargeting
  /-- Whether a new target comes from the first block of a period. -/
  first : readLE S.start (a + 117#64) 1 = flagWord p.enforceBip94
  /-- The length of a period. -/
  timespan : readLE S.start (a + 152#64) 8 = BitVec.ofNat 64 (p.targetTimespan * 1000000000)
  /-- Whether a late block may have the lowest difficulty. -/
  minimum : readLE S.start (a + 176#64) 1 = flagWord p.allowMinDifficultyBlocks
  /-- How late such a block has to be. -/
  late : p.allowMinDifficultyBlocks = true →
    readLE S.start (a + 184#64) 8 = BitVec.ofNat 64 (p.targetSpacing * 2 * 1000000000)
  /-- The numbers are small. -/
  small : p.targetTimespan * 4 < 2 ^ 32
  /-- A quarter of a period has a second. -/
  long : 4 ≤ p.targetTimespan

end BtcLean.Impl.ISA.RV64.Go
