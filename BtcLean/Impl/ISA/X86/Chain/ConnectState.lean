import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectEach
import BtcLean.Impl.ISA.X86.Chain.BtcdBoxHash
import BtcLean.Impl.ISA.X86.Chain.BtcdConnectCall
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled

/-!
  # The state of btcd's connectTransactions between two transactions on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Fresh Given Now Pool SpentAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `connectTransactions` writes besides the coins. -/
abbrev connectAllWrites (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551544#64, 72), (x + 8#64, 24), (v + 8#64, 32)]

/-- What it relies on. The block is at `b`. -/
abbrev connectAllHolds (x v b : Word) : List (Word × Nat) :=
  [(x + 18446744073709551544#64, 72), (x + 8#64, 24), (v + 8#64, 32), (x, 8), (v, 8),
    (b + 64#64, 4)]

/-- The state of `connectTransactions` between two transactions. The ranges `ks` have the hash of
the block. -/
structure ConnectState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v b : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word) (txs : List Tx)
    (hs₀ hs zs ks : List (Word × Nat)) (h : Word) (n : Nat) (t : CoinTable) (c : List Coin)
    (e : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551544#64) depth (connectAllWrites x v)
    (connectAllHolds x v b) new k heap
  /-- The function owns the coins, the ids and the slice. -/
  pool : Pool G.base S A (x + 18446744073709551544#64) (connectAllHolds x v b) (hs ++ zs) heap
  /-- It owns the hash. -/
  other : Pool G.base S A (x + 18446744073709551544#64) (connectAllHolds x v b) ks heap
  /-- These ranges are separate. -/
  off : ∀ s ∈ hs ++ zs, Away s ks
  /-- The coins are not in the slice. -/
  far : ∀ s ∈ hs, Away s zs
  /-- The coins and the ids. -/
  coins : BlockCoins G.base S V heap p bs txs hs t n
  /-- The slice. -/
  spent : SpentAt G.base S heap h zs c e
  /-- All ranges are new or belong to the caller. -/
  fresh : ∀ s ∈ hs ++ zs, Fresh G.base A.mem heap (hs₀ ++ zs) s
  /-- The hash has not changed. -/
  same : ∀ s ∈ ks, Same s A.mem heap

end BtcLean.Impl.ISA.X86.Chain
