import BtcLean.Impl.ISA.X86.Chain.ConnectCode
import BtcLean.Impl.ISA.RV64.Chain.NeedAt

/-!
  # The state of btcd's checkBIP0030 in its first loop on x86-64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Fresh Given Now Pool)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `checkBIP0030` writes besides the coins and the array. -/
abbrev repeatWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551288#64, 328), (x + 8#64, 32)]

/-- What it relies on. The view is at `v`, and the BlockChain is at `b`. -/
abbrev repeatHolds (x v b : Word) : List (Word × Nat) :=
  [(x + 18446744073709551288#64, 328), (x + 8#64, 32), (x, 8), (v, 8), (b + 184#64, 8)]

/-- The state of `checkBIP0030` in its first loop. The coin cache in the ranges `cs` has not changed
since `m`. -/
structure RepeatState (G : Program) (S : Given) (V : CoinMapView) (A : Activation)
    (x v b : Word) (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word)
    (txs : List Tx) (hs₀ hs cs ks : List (Word × Nat)) (n : Nat) (t : CoinTable)
    (m heap : Memory) : Prop where
  /-- The code. -/
  code : ConnectCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551288#64) depth (repeatWrites x) (repeatHolds x v b) new
    k heap
  /-- The function owns the coins and the ids. -/
  pool : Pool G.base S A (x + 18446744073709551288#64) (repeatHolds x v b) hs heap
  /-- It owns the cache. -/
  cache : Pool G.base S A (x + 18446744073709551288#64) (repeatHolds x v b) cs heap
  /-- It owns other ranges. -/
  other : Pool G.base S A (x + 18446744073709551288#64) (repeatHolds x v b) ks heap
  /-- These ranges are separate. -/
  far : ∀ s ∈ hs, Away s (cs ++ ks)
  /-- The cache is, too. -/
  off : ∀ s ∈ cs, Away s ks
  /-- The coins and the ids. -/
  coins : BlockCoins G.base S V heap p bs txs hs t n
  /-- The cache is as before. -/
  same : ∀ s ∈ cs, Same s m heap
  /-- The coins are new or belong to the caller. -/
  fresh : ∀ s ∈ hs, Fresh G.base A.mem heap hs₀ s

end BtcLean.Impl.ISA.X86.Chain
