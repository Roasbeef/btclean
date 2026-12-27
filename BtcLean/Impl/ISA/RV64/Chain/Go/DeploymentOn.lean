import BtcLean.Impl.ISA.RV64.Chain.Go.Deployment
import BtcLean.Impl.ISA.RV64.Chain.Go.DeploymentStates

/-!
  # btcd's answer about one deployment for one block

  A function asks for the same block more than once. The contract of `deploymentState` for
  this block says when the answer is that the deployment is active.

  Checked claims:
  * `DeploymentStates.on`: the contract for all blocks gives the one for a known chain.
  * `Deployment.on`: the contract without maps is a special case.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- For the chain and the block at these addresses, the deployment `id` is active exactly if
`active` holds. The answers are in the view `D`. -/
structure DeploymentOn (G : Program) (S : Given) (D : DeploymentView) (chain node id : Word)
    (active : Prop) : Prop where
  /-- The call. -/
  state : ∀ (r : Nat → Word) (m : Memory) (ds : List (Word × Nat)), D.holds m ds →
    Ready G S r m [(r 2 + 8#64, 24)] ds D.deep D.cost → (∀ s ∈ ds, Able G S s) →
    Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24) → r 10 = chain → r 11 = node → r 12 = id →
    Leads G.p G.lib ⟨deploymentBase, r, m⟩
      (Returned G ⟨deploymentBase, r, m⟩ ((r 2 + 8#64, 24) :: ds) D.cost fun q heap =>
        q 11 = 0#64 ∧ (q 10 &&& 255#64 = 3#64 ↔ active) ∧
          ∃ ds', D.holds heap ds' ∧ ∀ s ∈ ds', Fresh G m heap ds s)
  /-- Only the ranges of the maps and the lock matter. -/
  same : ∀ {m m' ds}, D.holds m ds → (∀ s ∈ ds, Same s m m') → D.holds m' ds

variable {G : Program} {S : Given} {D : DeploymentView} {chain node id : Word}
  {known : List BlockHeader → Prop} {active : Word → List BlockHeader → Prop}
  {l : List BlockHeader} {rule : Prop}

/-- The contract for all blocks gives the one for a known chain. -/
theorem DeploymentStates.on (states : DeploymentStates G S D chain known active)
    (node_ : ChainAt G S node l) (here : known l) (lt : id.toNat < 5) (rules : active id l ↔ rule) :
    DeploymentOn G S D chain node id rule where
  state r m ds holds ready able spill at10 at11 at12 := by
    subst at11 at12
    exact (states.state r m ds l at10 node_ here lt holds ready able spill).mono fun t back =>
      back.imp fun q heap ⟨error, value, out⟩ => ⟨error, value.trans rules, out⟩
  same := states.same

/-- The view of a program that keeps no answers. -/
def noAnswers (G : Program) : DeploymentView where
  holds _ ds := ds = []
  cost := G.fee
  deep := G.deep

/-- The contract without maps is a special case. -/
theorem Deployment.on (state : Deployment G S chain node id rule) :
    DeploymentOn G S (noAnswers G) chain node id rule where
  state r m ds holds ready _ spill at10 at11 at12 := by
    obtain rfl : ds = [] := holds
    exact (state.state r m ready spill at10 at11 at12).mono fun t back =>
      back.imp fun q heap ⟨error, value⟩ => ⟨error, value, [], rfl, fun _ mem => (nomatch mem)⟩
  same holds _ := holds

end BtcLean.Impl.ISA.RV64.Go
