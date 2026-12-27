import BtcLean.Impl.ISA.RV64.Chain.BtcdMissEach
import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedWrite
import BtcLean.Impl.ISA.X86.Chain.CoinRuntime
import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoinCalls
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled
import BtcLean.Impl.ISA.X86.Chain.Go.Commit

/-!
  # The state of the loop in btcd's fetchUtxos on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Activation Given Now Pool)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `fetchUtxos` writes. -/
abbrev missWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551456#64, 160), (x + 8#64, 40)]

/-- What it relies on. The view is at `v`. -/
abbrev missHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551456#64, 160), (x + 8#64, 40), (x, 8), (v, 8)]

/-- The state of the loop of `fetchUtxos`. The ranges `hs` have not changed since `m`. The ranges
`ks` are new. -/
structure MissState (G : Program) (S : Given) (A : Activation) (x v : Word) (depth : Nat)
    (new : List (Word × Nat)) (k : Nat) (hs ks : List (Word × Nat)) (m heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551456#64) depth (missWrites x) (missHolds x v) new k heap
  /-- The function owns the coins and the cache. -/
  pool : Pool G.base S A (x + 18446744073709551456#64) (missHolds x v) hs heap
  /-- It owns other ranges. -/
  other : Pool G.base S A (x + 18446744073709551456#64) (missHolds x v) ks heap
  /-- These ranges are separate. -/
  far : ∀ s ∈ hs, Away s ks
  /-- The coins and the cache have not changed. -/
  same : ∀ s ∈ hs, Same s m heap

end BtcLean.Impl.ISA.X86.Chain
