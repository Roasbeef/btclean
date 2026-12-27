import BtcLean.Consensus.Header.Version
import BtcLean.Impl.ISA.RV64.Chain.Go.ConnectParams
import BtcLean.Impl.ISA.RV64.Chain.Go.DeploymentStates
import BtcLean.Impl.ISA.RV64.Chain.JoinState

/-!
  # The state behind the coins in btcd's checkConnectBlock on RV64

  Behind the loops over the coins, the function decides which soft forks count. It asks
  `deploymentState`, which may change its maps.

  Checked claims:
  * `RuleState.join`: the state is one of the loops before, and the maps stay as they are.
  * `RuleState.stores`: writes to the stack frame keep the state.
  * `JoinState.rule`: the state after the loops.
  * `JoinError.rules`: an error of the loops before.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The state of the function. The deployments lie in the ranges `ds`. The function leaves the
ranges `ks` as they were in the memory `m`. -/
structure RuleState (G : Program) (S : Given) (V : CoinMapView) (D : DeploymentView)
    (A : Activation) (x v : Word) (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word)
    (bs : List Word) (txs : List Tx) (hs₀ ds₀ hs ds ks : List (Word × Nat)) (t : CoinTable)
    (n : Nat) (m heap : Memory) : Prop where
  /-- The code. -/
  code : SequenceCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551368#64) depth (joinWrites x v) (joinHolds x v) new k heap
  /-- The function owns the coins and the ids. -/
  pool : Pool G S A (x + 18446744073709551368#64) (joinHolds x v) hs heap
  /-- It owns the maps with the deployments. -/
  states : Pool G S A (x + 18446744073709551368#64) (joinHolds x v) ds heap
  /-- It owns the other ranges. -/
  others : Pool G S A (x + 18446744073709551368#64) (joinHolds x v) ks heap
  /-- The coins are separate from the other ranges. -/
  far : ∀ s ∈ hs, Away s ks
  /-- The maps are separate from both. -/
  off : ∀ s ∈ ds, Away s (hs ++ ks)
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n
  /-- The deployments. -/
  holds : D.holds heap ds
  /-- The other ranges are as before. -/
  same : ∀ s ∈ ks, Same s m heap
  /-- The coins are new or belong to the caller. -/
  fresh : ∀ s ∈ hs, Fresh G A.mem heap hs₀ s
  /-- So do the maps. -/
  kept : ∀ s ∈ ds, Fresh G A.mem heap ds₀ s

/-- What the function decides from the height and the version of the block: whether it checks the
scripts, and whether the rules of BIP66 and BIP65 count. -/
structure JoinRules (u : Nat → Word) (run der locks : Prop) [Decidable run] [Decidable der]
    [Decidable locks] (m : Memory) : Prop where
  /-- The flag for the scripts. -/
  run : readLE m (u 2 + 18446744073709551419#64) 1 = if run then 1#64 else 0#64
  /-- The flag for BIP66. -/
  der : readLE m (u 2 + 18446744073709551421#64) 1 = if der then 1#64 else 0#64
  /-- The flag for BIP65. -/
  locks : readLE m (u 2 + 18446744073709551422#64) 1 = if locks then 1#64 else 0#64

/-- The function returns a RuleError. The ranges `ks` are as they were in the memory `m`. The
deployments are in new ranges or in those of the caller. -/
def RuleError (G : Program) (D : DeploymentView) (start : Memory) (ds₀ ks : List (Word × Nat))
    (m : Memory) (q : Nat → Word) (last : Memory) : Prop :=
  q 10 = ruleErrorTable ∧ (∀ s ∈ ks, Same s m last) ∧ (∀ s ∈ ks, Fresh G start last ks s) ∧
    ∃ ds, D.holds last ds ∧ ∀ s ∈ ds, Fresh G start last ds₀ s

variable {G : Program} {S : Given} {V : CoinMapView} {D : DeploymentView} {A : Activation}
  {x v p chain : Word} {depth k n : Nat} {new hs₀ ds₀ hs ds ks : List (Word × Nat)}
  {bs : List Word} {txs : List Tx} {t : CoinTable} {m heap start last : Memory}
  {active : Word → List BlockHeader → Prop} {q : Nat → Word}

/-- The state is one of the loops before. All other ranges stay from here on. -/
theorem RuleState.join (h : RuleState G S V D A x v depth new k p bs txs hs₀ ds₀ hs ds ks t n m
    heap) : JoinState G S V A x v depth new k p bs txs hs₀ hs (ds ++ ks) t n heap heap where
  code := h.code
  now := h.now
  pool := h.pool
  others := h.states.join h.others
  far := fun s mem q one x hit other => (List.mem_append.mp one).elim
    (fun one => h.off q one s (List.mem_append_left _ mem) x other hit)
    fun one => h.far s mem q one x hit other
  coins := h.coins
  same := fun _ _ _ _ => rfl
  fresh := h.fresh

/-- The function writes only what the calls leave alone. -/
theorem joinWrites_held : Covered (joinWrites x v) (joinHolds x v) := fun s mem =>
  ⟨s, List.mem_append_left [(v, 8)] mem, .refl⟩

/-- Writes to the stack frame keep the state. -/
theorem RuleState.stores (h : RuleState G S V D A x v depth new k p bs txs hs₀ ds₀ hs ds ks t n m
    heap) (maps : CoinMapLibrary G V) (states : DeploymentStates G S D chain active)
    (stores : Changes (joinWrites x v) heap last) (code : SequenceCode G.p last) :
    RuleState G S V D A x v depth new k p bs txs hs₀ ds₀ hs ds ks t n m last := by
  have ⟨now, pool⟩ := h.now.commit h.pool (stores.mono fun _ => List.mem_append_left _)
  have dpool := (h.now.commit h.states (stores.mono fun _ => List.mem_append_left _)).2
  have others := (h.now.commit h.others (stores.mono fun _ => List.mem_append_left _)).2
  exact ⟨code, now, pool, dpool, others, h.far, h.off,
    h.coins.same maps (h.pool.same joinWrites_held stores),
    states.same h.holds (h.states.same joinWrites_held stores),
    same_all h.same (h.others.same joinWrites_held stores),
    fun s mem => (h.fresh s mem).last (pool.held s mem),
    fun s mem => (h.kept s mem).last (dpool.held s mem)⟩

/-- The state behind the loops, if the deployments are among the other ranges. -/
theorem JoinState.rule (h : JoinState G S V A x v depth new k p bs txs hs₀ hs (ds ++ ks) t n m heap)
    (states : DeploymentStates G S D chain active) (holds : D.holds m ds)
    (kept : ∀ s ∈ ds, Fresh G A.mem m ds₀ s) (off : ∀ s ∈ ds, Away s ks) :
    RuleState G S V D A x v depth new k p bs txs hs₀ ds₀ hs ds ks t n m heap where
  code := h.code
  now := h.now
  pool := h.pool
  states := h.others.split.1
  others := h.others.split.2
  far := fun s mem q one => h.far s mem q (List.mem_append_right _ one)
  off := fun s mem q one => (List.mem_append.mp one).elim
    (fun one x hit other => h.far q one s (List.mem_append_left _ mem) x other hit) (off s mem q)
  coins := h.coins
  holds := states.same holds fun s mem => h.same s (List.mem_append_left _ mem)
  same := fun s mem => h.same s (List.mem_append_right _ mem)
  fresh := h.fresh
  kept := fun s mem => (kept s mem).last (h.others.split.1.held s mem)

/-- An error of the loops before. -/
theorem JoinError.rules (h : JoinError G start (ds ++ ks) heap q last)
    (states : DeploymentStates G S D chain active) (holds : D.holds heap ds)
    (kept : ∀ s ∈ ds, Fresh G start heap ds₀ s) (same : ∀ s ∈ ks, Same s m heap)
    (fresh : ∀ s ∈ ks, Fresh G start heap ks s) : RuleError G D start ds₀ ks m q last := by
  obtain ⟨table, all, live⟩ := h
  refine ⟨table, fun s mem => same_trans (same s mem) (all s (List.mem_append_right _ mem)),
    fun s mem x hit => ?_, ds, states.same holds fun s mem => all s (List.mem_append_left _ mem),
    fun s mem x hit => ?_⟩
  · obtain ⟨one, two, three, -⟩ := live s (List.mem_append_right _ mem) x hit
    exact ⟨one, two, three, (fresh s mem x hit).2.2.2⟩
  · obtain ⟨one, two, three, -⟩ := live s (List.mem_append_left _ mem) x hit
    exact ⟨one, two, three, (kept s mem x hit).2.2.2⟩

end BtcLean.Impl.ISA.RV64.Chain
