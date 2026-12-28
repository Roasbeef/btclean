import BtcLean.Impl.ISA.RV64.Decode.Chunk
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # The variables of the pools of btcd on x86-64

  The initialization of the package `wire` creates the pools and stores their
  addresses. No function changes these variables afterwards.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.RV64.Decode (chunkSize)
open BtcLean.Impl.ISA.X86.Go Wide

/-- The structure for the class `i` lies at `pool i`. -/
structure PoolGlobals (G : Program) (S : Given) (pool : Nat → Word) : Prop where
  /-- The table of the sizes can be read. -/
  sizes_shown : Shown (reads G.p) 8 (0xf4ce40#64, 32)
  /-- No function changes it. -/
  sizes_own : Within S.I (0xf4ce40#64, 32)
  /-- It has the four sizes. -/
  sizes : ∀ i < 4, readLE S.start (0xf4ce40#64 + BitVec.ofNat 64 (8 * i)) 8 =
    BitVec.ofNat 64 (chunkSize i)
  /-- The table of the pools can be read. -/
  pools_shown : Shown (reads G.p) 8 (0xfb2320#64, 32)
  /-- No function changes it. -/
  pools_own : Within S.I (0xfb2320#64, 32)
  /-- It has the addresses of the pools. -/
  pools : ∀ i < 4, readLE S.start (0xfb2320#64 + BitVec.ofNat 64 (8 * i)) 8 = pool i
  /-- The pointer to the channel of a pool can be read. -/
  channel_shown : ∀ i < 4, Shown (reads G.p) 8 (pool i, 8)
  /-- No function changes it. -/
  channel_own : ∀ i < 4, Within S.I (pool i, 8)

end BtcLean.Impl.ISA.X86.BtcdDecode
