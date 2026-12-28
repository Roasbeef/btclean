import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectEnd
import BtcLean.Impl.ISA.RV64.Chain.FastSite
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinCache

/-!
  # The first checks of btcd's checkConnectBlock on RV64

  Loading coins may replace the storage of the view and of the cache, and it adds the scripts of
  new entries to the inputs of the run.

  Checked claims:
  * `Fresh.living`: a new range stays new while it is in use.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- A new range stays new while it is in use. -/
theorem Fresh.living {G : Program} {m heap last : Memory} {old : List (Word × Nat)}
    {s : Word × Nat} (h : Fresh G m heap old s)
    (live : ∀ x, G.heap.live heap x → G.heap.live last x) : Fresh G m last old s := fun x hit =>
  ⟨(h x hit).1, (h x hit).2.1, live x (h x hit).2.2.1, (h x hit).2.2.2⟩

/-- The coins in the entries `es` are those of `U` for the outpoints `os`, and `t'` is the view `t`
with these entries. -/
def CoinTable.Loads (U : OutPoint → Option Coin) (t : CoinTable) (os : List OutPoint)
    (t' : CoinTable) : Prop :=
  ∃ es, os.map U = es.map coinOf ∧ t' = t.load (os.zip es)

/-- The run between two checks. The function owns the coins and the ids in the ranges `hs`, the
cache in `cs`, and the maps with the deployments in `ds`. The ranges `ks` stay as they are. -/
structure CheckState (G : Program) (S : Go.Given) (V : CoinMapView) (C : CacheView)
    (D : DeploymentView) (A : Activation) (x v : Word) (depth : Nat) (new : List (Word × Nat))
    (k : Nat) (p c : Word) (bs : List Word) (txs : List Tx) (hs cs ds ks : List (Word × Nat))
    (t : CoinTable) (n n' : Nat) (U : OutPoint → Option Coin) (heap : Memory) : Prop where
  /-- The code. -/
  code : JoinCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551384#64) depth (joinWrites x v) (joinHolds x v) new k heap
  /-- The view. -/
  pool : Pool G S A (x + 18446744073709551384#64) (joinHolds x v) hs heap
  /-- The cache. -/
  cache : Pool G S A (x + 18446744073709551384#64) (joinHolds x v) cs heap
  /-- The deployments. -/
  states : Pool G S A (x + 18446744073709551384#64) (joinHolds x v) ds heap
  /-- The other ranges. -/
  others : Pool G S A (x + 18446744073709551384#64) (joinHolds x v) ks heap
  /-- The view is separate from the cache. -/
  far : ∀ s ∈ hs, Away s cs
  /-- Both are separate from the rest. -/
  off : ∀ s ∈ hs ++ cs, Away s (ds ++ ks)
  /-- So are the deployments. -/
  apart : ∀ s ∈ ds, Away s ks
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n
  /-- The coins of the cache. -/
  holds : C.holds S heap c cs U n'
  /-- The deployments. -/
  known : D.holds heap ds

/-- What the function keeps in all cases. The run had the inputs `S` and the memory `start` at
first, and the caller owned the ranges `old` and `ds₀`. The inputs `S'` are those of `S` and the
new ranges `N`. -/
structure CheckKept (G : Program) (S : Go.Given) (C : CacheView) (D : DeploymentView)
    (start : Memory) (c : Word) (old ds₀ ks : List (Word × Nat)) (U : OutPoint → Option Coin)
    (most : Nat) (S' : Go.Given) (N cs : List (Word × Nat)) (last : Memory) : Prop where
  /-- The old inputs are inputs. -/
  grow : Extends S S'
  /-- All others are new. -/
  more : ∀ x, S'.I x → S.I x ∨ ∃ s ∈ N, Hits s x
  /-- Their ranges are. -/
  made : ∀ s ∈ N, Fresh G start last [] s
  /-- The inputs have their values. -/
  still : Still S'.I S'.start last
  /-- The cache has the same coins. -/
  holds : ∃ n ≤ most, C.holds S' last c cs U n
  /-- Its storage is new or belongs to the caller. -/
  fresh : ∀ s ∈ cs, Fresh G start last old s
  /-- It is no input. -/
  clear : ∀ s ∈ cs, Away s N
  /-- The other ranges are the same. -/
  same : ∀ s ∈ ks, Same s start last
  /-- The deployments. -/
  states : ∃ ds, D.holds last ds ∧ ∀ s ∈ ds, Fresh G start last ds₀ s

/-- The view at `v` has the coins `t` and the hash `hash`. -/
def CheckView (G : Program) (V : CoinMapView) (start : Memory) (v p : Word) (bs : List Word)
    (txs : List Tx) (old ks : List (Word × Nat)) (t : CoinTable) (hash : Hash256) (S' : Go.Given)
    (N cs : List (Word × Nat)) (last : Memory) : Prop :=
  readLE last v 8 = p ∧ Symbolic.Bytes last (v + 8#64) hash.bytes ∧ ∃ hs n,
    BlockCoins G S' V last p bs txs hs t n ∧ (∀ s ∈ hs, Fresh G start last old s) ∧
    ∀ s ∈ hs, Away s ([(v, 40)] ++ (N ++ (cs ++ ks)))

end BtcLean.Impl.ISA.RV64.Chain
