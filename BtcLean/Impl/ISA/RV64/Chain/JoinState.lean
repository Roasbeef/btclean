import BtcLean.Impl.ISA.BlockRules.BlockJoin
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectEach
import BtcLean.Impl.ISA.RV64.Chain.SequenceCode

/-!
  # The state of btcd's checkConnectBlock on RV64

  The function has a frame of 248 bytes. It owns the coins of the view and the ids. Other ranges
  belong to the coin cache and to the maps for the deployments, and most parts of the function
  leave them alone. The definitions of this file say what stays true during a run.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What the function knows about the transactions of a block that has passed the first checks. -/
structure JoinTxs (txs : List Tx) : Prop where
  /-- The sizes. -/
  small : ∀ tx ∈ txs, Bounded tx
  /-- There are not many inputs. -/
  few : ∀ tx ∈ txs, tx.body.inputs.val.length < 2 ^ 24
  /-- Each transaction has an input. -/
  pos : ∀ tx ∈ txs, 0 < tx.body.inputs.val.length
  /-- The amounts are in range. -/
  sums : ∀ tx ∈ txs, tx.valueOut ≤ Consensus.maxMoney
  /-- Only the first transaction is a coinbase. -/
  first : ∀ (i : Nat) (lt : i < txs.length), txs[i].Coinbase ↔ i = 0
  /-- There are not many transactions. -/
  length : txs.length < 2 ^ 24

/-- The ranges that the function writes itself: its frame, the storage of the caller for the
arguments, and the hash in the view at `v`. -/
def joinWrites (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551368#64, 248), (x + 8#64, 40), (v + 8#64, 32)]

/-- The ranges that a call leaves alone. -/
def joinHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551368#64, 248), (x + 8#64, 40), (v + 8#64, 32), (v, 8)]

/-- The state of the function. It leaves the ranges `ks` as they were in the memory `m`. -/
structure JoinState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word)
    (txs : List Tx) (hs₀ hs ks : List (Word × Nat)) (t : CoinTable) (n : Nat) (m heap : Memory) :
    Prop where
  /-- The code. -/
  code : SequenceCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551368#64) depth (joinWrites x v) (joinHolds x v) new k heap
  /-- The function owns the coins and the ids. -/
  pool : Pool G S A (x + 18446744073709551368#64) (joinHolds x v) hs heap
  /-- It owns the other ranges. -/
  others : Pool G S A (x + 18446744073709551368#64) (joinHolds x v) ks heap
  /-- The ranges are separate. -/
  far : ∀ s ∈ hs, Away s ks
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n
  /-- The other ranges are as before. -/
  same : ∀ s ∈ ks, Same s m heap
  /-- The coins are new or belong to the caller. -/
  fresh : ∀ s ∈ hs, Fresh G A.mem heap hs₀ s

/-- What the function keeps on its stack. The arguments are the BlockChain, the node, the block
and the view, and there is no list for the spent coins. -/
structure JoinKept (u : Nat → Word) (p : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551368#64) 8 = u 1
  /-- The BlockChain. -/
  chain : readLE m (u 2 + 8#64) 8 = u 10
  /-- The node. -/
  node : readLE m (u 2 + 16#64) 8 = u 11
  /-- The block. -/
  block : readLE m (u 2 + 24#64) 8 = u 12
  /-- The view. -/
  view : readLE m (u 2 + 32#64) 8 = u 13
  /-- There is no list. -/
  list : readLE m (u 2 + 40#64) 8 = 0#64
  /-- The place for the hash of the last block in the view. -/
  best : readLE m (u 2 + 18446744073709551512#64) 8 = u 13 + 8#64
  /-- The hash of the node. -/
  hash : readLE m (u 2 + 18446744073709551544#64) 8 = u 11 + 16#64
  /-- The map of the view. -/
  map : readLE m (u 13) 8 = p

/-- What the function computes before the loops: the slice of transactions and the flags for the
script hashes and the witnesses. -/
structure JoinSetup (u : Nat → Word) (d : Word) (len : Nat) (p2sh segwit : Prop) [Decidable p2sh]
    [Decidable segwit] (m : Memory) : Prop where
  /-- The array of the transactions. -/
  data : readLE m (u 2 + 18446744073709551528#64) 8 = d
  /-- The number of transactions. -/
  size : readLE m (u 2 + 18446744073709551424#64) 8 = BitVec.ofNat 64 len
  /-- The flag for script hashes. -/
  hashes : readLE m (u 2 + 18446744073709551420#64) 1 = if p2sh then 1#64 else 0#64
  /-- The flag for witnesses. -/
  witness : readLE m (u 2 + 18446744073709551418#64) 1 = if segwit then 1#64 else 0#64
  /-- The state of the deployment for witnesses. It is three if the deployment is active. -/
  state : readLE m (u 2 + 18446744073709551504#64) 8 = 3#64 ↔ segwit

/-- The function returns a RuleError. The ranges `ks` are as they were in the memory `m`. -/
def JoinError (G : Program) (start : Memory) (ks : List (Word × Nat)) (m : Memory)
    (q : Nat → Word) (last : Memory) : Prop :=
  q 10 = ruleErrorTable ∧ (∀ s ∈ ks, Same s m last) ∧ ∀ s ∈ ks, Fresh G start last ks s

end BtcLean.Impl.ISA.RV64.Chain
