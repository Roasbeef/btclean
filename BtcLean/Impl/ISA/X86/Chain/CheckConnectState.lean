import BtcLean.Impl.ISA.X86.Chain.CheckConnectCode
import BtcLean.Impl.ISA.X86.Chain.CheckConnectCalls

/-!
  # The state of btcd's checkConnectBlock between two transactions on x86-64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Fresh Given Now Pool SpentAt)
open BtcLean.Impl.ISA.Symbolic
open Wide Go BlockRules

/-- What `checkConnectBlock` writes besides the coins: its frame, the storage of the caller for
the arguments, the hash in the view at `v`, and the locks of the block index at `i` and of the
best chain at `c`. -/
abbrev checkConnectWrites (x v i c : Word) : List (Word × Nat) :=
  [(x + 18446744073709551376#64, 240), (x + 8#64, 40), (v + 8#64, 32), (i, 4), (c, 4)]

/-- What it relies on. -/
abbrev checkConnectHolds (x v i c : Word) : List (Word × Nat) :=
  [(x + 18446744073709551376#64, 240), (x + 8#64, 40), (v + 8#64, 32), (i, 4), (c, 4), (x, 8),
    (v, 8)]

/-- The state of the loop over the transactions. The ranges `ks` stay as they were in the memory
`m`. -/
structure CheckConnectState (G : Program) (S : Given) (V : CoinMapView) (A : Activation)
    (x v i c : Word) (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word)
    (txs : List Tx) (hs₀ hs zs ks : List (Word × Nat)) (h : Word) (n : Nat) (t : CoinTable)
    (coins : List Coin) (e : Nat) (m heap : Memory) : Prop where
  /-- The code. -/
  code : CheckConnectCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551376#64) depth (checkConnectWrites x v i c)
    (checkConnectHolds x v i c) new k heap
  /-- The function owns the coins, the ids and the slice. -/
  pool : Pool G.base S A (x + 18446744073709551376#64) (checkConnectHolds x v i c) (hs ++ zs) heap
  /-- It owns the other ranges. -/
  other : Pool G.base S A (x + 18446744073709551376#64) (checkConnectHolds x v i c) ks heap
  /-- These ranges are separate. -/
  off : ∀ s ∈ hs ++ zs, Away s ks
  /-- The coins are not in the slice. -/
  far : ∀ s ∈ hs, Away s zs
  /-- The coins and the ids. -/
  table : BlockCoins G.base S V heap p bs txs hs t n
  /-- The slice. -/
  spent : SpentAt G.base S heap h zs coins e
  /-- All ranges are new or belong to the caller. -/
  fresh : ∀ s ∈ hs ++ zs, Fresh G.base A.mem heap (hs₀ ++ zs) s
  /-- The other ranges have not changed. -/
  same : ∀ s ∈ ks, Same s m heap

end BtcLean.Impl.ISA.X86.Chain
