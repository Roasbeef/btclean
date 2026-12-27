import BtcLean.Impl.ISA.RV64.Chain.BtcdMissEach
import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedWrite
import BtcLean.Impl.ISA.X86.Chain.CoinRuntime
import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoinCalls
import BtcLean.Impl.ISA.X86.Chain.Go.Commit
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled

/-!
  # What btcd's fetchUtxos keeps on its stack on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What the function keeps on its stack. -/
structure MissKept (u : Nat → Word) (len : Nat) (p : Word) (m : Memory) : Prop where
  /-- The view. -/
  view : readLE m (u 4 + 8#64) 8 = u 0
  /-- The cache. -/
  cache : readLE m (u 4 + 16#64) 8 = u 3
  /-- The array of the outpoints. -/
  list : readLE m (u 4 + 24#64) 8 = u 1
  /-- Their number. -/
  count : readLE m (u 4 + 32#64) 8 = BitVec.ofNat 64 len
  /-- The map of the view. -/
  map : readLE m (u 0) 8 = p

end BtcLean.Impl.ISA.X86.Chain
