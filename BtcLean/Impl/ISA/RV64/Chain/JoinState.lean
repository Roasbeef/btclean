import BtcLean.Impl.ISA.RV64.Chain.JoinCode
import BtcLean.Impl.ISA.BlockRules.BlockJoin
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectEach
import BtcLean.Impl.ISA.RV64.Chain.JoinKept
import BtcLean.Impl.ISA.RV64.Chain.JoinSetup
import BtcLean.Impl.ISA.RV64.Chain.JoinTxs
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

/-- The ranges that the function writes itself: its frame, the storage of the caller for the
arguments, and the hash in the view at `v`. -/
def joinWrites (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551384#64, 232), (x + 8#64, 40), (v + 8#64, 32)]

/-- The ranges that a call leaves alone. -/
def joinHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551384#64, 232), (x + 8#64, 40), (v + 8#64, 32), (v, 8)]

/-- The state of the function. It leaves the ranges `ks` as they were in the memory `m`. -/
structure JoinState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word)
    (txs : List Tx) (hs₀ hs ks : List (Word × Nat)) (t : CoinTable) (n : Nat) (m heap : Memory) :
    Prop where
  /-- The code. -/
  code : JoinCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551384#64) depth (joinWrites x v) (joinHolds x v) new k heap
  /-- The function owns the coins and the ids. -/
  pool : Pool G S A (x + 18446744073709551384#64) (joinHolds x v) hs heap
  /-- It owns the other ranges. -/
  others : Pool G S A (x + 18446744073709551384#64) (joinHolds x v) ks heap
  /-- The ranges are separate. -/
  far : ∀ s ∈ hs, Away s ks
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n
  /-- The other ranges are as before. -/
  same : ∀ s ∈ ks, Same s m heap
  /-- The coins are new or belong to the caller. -/
  fresh : ∀ s ∈ hs, Fresh G A.mem heap hs₀ s

/-- The function returns a RuleError. The ranges `ks` are as they were in the memory `m`. -/
def JoinError (G : Program) (start : Memory) (ks : List (Word × Nat)) (m : Memory)
    (q : Nat → Word) (last : Memory) : Prop :=
  q 10 = ruleErrorTable ∧ (∀ s ∈ ks, Same s m last) ∧ ∀ s ∈ ks, Fresh G start last ks s

end BtcLean.Impl.ISA.RV64.Chain
