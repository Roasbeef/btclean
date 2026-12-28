import BtcLean.Impl.ISA.RV64.Decode.Chunk

/-!
  # The variables of the pools

  The initialization of the package `wire` creates the pools and stores their
  addresses. No function changes these variables afterwards.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The structure for the class `i` lies at `pool i`. -/
structure PoolGlobals (G : Program) (S : Given) (pool : Nat → Word) : Prop where
  /-- The table of the sizes can be read. -/
  sizes_shown : Shown G.p.readable 8 (0xa22de0#64, 32)
  /-- No function changes it. -/
  sizes_own : Within S.I (0xa22de0#64, 32)
  /-- It has the four sizes. -/
  sizes : ∀ i < 4, readLE S.start (0xa22de0#64 + BitVec.ofNat 64 (8 * i)) 8 =
    BitVec.ofNat 64 (chunkSize i)
  /-- The table of the pools can be read. -/
  pools_shown : Shown G.p.readable 8 (0xa88420#64, 32)
  /-- No function changes it. -/
  pools_own : Within S.I (0xa88420#64, 32)
  /-- It has the addresses of the pools. -/
  pools : ∀ i < 4, readLE S.start (0xa88420#64 + BitVec.ofNat 64 (8 * i)) 8 = pool i
  /-- The pointer to the channel of a pool can be read. -/
  channel_shown : ∀ i < 4, Shown G.p.readable 8 (pool i, 8)
  /-- No function changes it. -/
  channel_own : ∀ i < 4, Within S.I (pool i, 8)

end BtcLean.Impl.ISA.RV64.Decode
