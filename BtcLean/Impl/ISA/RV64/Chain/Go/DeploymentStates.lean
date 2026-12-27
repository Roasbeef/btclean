import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Deployment
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # Repeated questions about a deployment

  `checkConnectBlock` asks `deploymentState` about three deployments, and about one of them
  again for each transaction. The function keeps its answers in maps and takes the lock of the
  block index. The structure of this file is an assumption about it. It says what stays true
  between two calls.

  Checked claims:
  * `leads_askDeployment`: a call of the function. Other ranges stay as they are.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- How the function stores its answers. -/
structure DeploymentView where
  /-- The maps and the lock lie in the ranges `ds`. -/
  holds : (m : Memory) → (ds : List (Word × Nat)) → Prop
  /-- One call takes at most this much from the heap. -/
  cost : Nat
  /-- One call needs at most this much of the stack. -/
  deep : Nat

/-- For the chain at this address, the deployment `id` is active in the block after the headers
`l` exactly if `active id l` holds. The block index has to know these headers, see `known`. -/
structure DeploymentStates (G : Program) (S : Given) (D : DeploymentView) (chain : Word)
    (known : List BlockHeader → Prop) (active : Word → List BlockHeader → Prop) : Prop where
  /-- Only the ranges of the maps and the lock matter. -/
  same : ∀ {m m' ds}, D.holds m ds → (∀ s ∈ ds, Same s m m') → D.holds m' ds
  /-- The call. X11 has the last block of the chain. -/
  state : ∀ (r : Nat → Word) (m : Memory) (ds : List (Word × Nat)) (l : List BlockHeader),
    r 10 = chain → ChainAt G S (r 11) l → known l → (r 12).toNat < 5 → D.holds m ds →
    Ready G S r m [(r 2 + 8#64, 24)] ds D.deep D.cost → (∀ s ∈ ds, Able G S s) →
    Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24) →
    Leads G.p G.lib ⟨deploymentBase, r, m⟩
      (Returned G ⟨deploymentBase, r, m⟩ ((r 2 + 8#64, 24) :: ds) D.cost fun q heap =>
        q 11 = 0#64 ∧ (q 10 &&& 255#64 = 3#64 ↔ active (r 12) l) ∧
          ∃ ds', D.holds heap ds' ∧ ∀ s ∈ ds', Fresh G m heap ds s)

variable {G : Program} {S : Given} {D : DeploymentView} {A : Activation} {m m' : Memory}
  {r : Nat → Word} {sp chain : Word} {known : List BlockHeader → Prop}
  {active : Word → List BlockHeader → Prop}
  {depth k : Nat} {w l new ks ds : List (Word × Nat)} {hl : List BlockHeader} {post : State → Prop}

/-- A call of `deploymentState`. The ranges `ks` stay as they are. -/
theorem leads_askDeployment (states : DeploymentStates G S D chain known active)
    (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l ds m)
    (other : Pool G S A sp l ks m) (far : ∀ s ∈ ds, Away s ks) (holds : D.holds m ds)
    (at10 : r 10 = chain) (node : ChainAt G S (r 11) hl) (here : known hl) (id : (r 12).toNat < 5)
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : D.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (cheap : D.cost ≤ k)
    (spill : Owned G.p.readable G.p.writable 8 (sp + 8#64, 24))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - D.cost) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ ds', D.holds heap ds' ∧
        Pool G S A sp l ds' heap ∧ (∀ s ∈ ds', Away s ks) ∧
          ∀ s ∈ ds', Fresh G A.mem heap ds s) ∧
        q 11 = 0#64 ∧ (q 10 &&& 255#64 = 3#64 ↔ active (r 12) hl) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨deploymentBase, r, m'⟩ post := by
  subst top
  have ready := now.ready_pool (qs := []) pool stores link rfl thread sub use nofun deep cheap
    ⟨nofun, trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 24)]) now pool other far
    (states.state r m' ds hl at10 node here id (states.same holds (pool.same inner stores)) ready
      pool.able spill) stores rfl thread sub use inner cheap
        fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, other, same, error, on, ds', holds, fresh⟩ := out
  obtain ⟨pool, away, fresh⟩ := renew ds' fresh
  exact next q heap top thread was after still spares
    ⟨other, same, ⟨ds', holds, pool, away, fresh⟩, error, on⟩ frozen

end BtcLean.Impl.ISA.RV64.Go
