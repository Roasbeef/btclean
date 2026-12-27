import BtcLean.Impl.ISA.X86.Chain.Go.DeploymentStates

/-!
  # btcd's answer about one deployment for one block on x86-64

  A function asks for the same block more than once. The contract of `deploymentState` for
  this block says when the answer is that the deployment is active.

  Checked claims:
  * `DeploymentStates.on`: the contract for all blocks gives the one for a known chain.
  * `Deployment.on`: the contract without maps is a special case.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Able ChainAt DeploymentView Fresh Given)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Wide

/-- For the chain and the block at these addresses, the deployment `id` is active exactly if
`active` holds. The answers are in the view `D`. -/
structure DeploymentOn (G : Program) (S : Given) (D : DeploymentView) (chain node id : Word)
    (active : Prop) : Prop where
  /-- The call. -/
  state : ∀ (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (ds : List (Word × Nat)),
    D.holds m ds → Ready G S r m [(r 4 + 8#64, 24)] ds D.deep D.cost →
    (∀ s ∈ ds, Able G.base S s) → (∀ s ∈ ds, Away s [(r 4, 8)]) →
    Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24) → r 0 = chain → r 3 = node → r 1 = id →
    Leads G.p G.lib ⟨deploymentBase, r, f, m, fs⟩
      (Returned G ⟨deploymentBase, r, f, m, fs⟩ ((r 4 + 8#64, 24) :: ds) D.cost fun q heap =>
        q 3 = 0#64 ∧ ((q 0).setWidth 8 = 3#8 ↔ active) ∧
          ∃ ds', D.holds heap ds' ∧ ∀ s ∈ ds', Fresh G.base m heap ds s)
  /-- Only the ranges of the maps and the lock matter. -/
  same : ∀ {m m' ds}, D.holds m ds → (∀ s ∈ ds, Same s m m') → D.holds m' ds

variable {G : Program} {S : Given} {D : DeploymentView} {chain node id : Word}
  {known : List BlockHeader → Prop} {active : Word → List BlockHeader → Prop}
  {l : List BlockHeader} {rule : Prop}

/-- The contract for all blocks gives the one for a known chain. -/
theorem DeploymentStates.on (states : DeploymentStates G S D chain known active)
    (node_ : ChainAt G.base S node l) (here : known l) (lt : id.toNat < 5)
    (rules : active id l ↔ rule) : DeploymentOn G S D chain node id rule where
  state r f m fs ds holds ready able apart spill at0 at3 at1 := by
    subst at3 at1
    exact (states.state r f m fs ds l at0 node_ here lt holds ready able apart spill).mono
      fun t back => by
        obtain ⟨error, value, out⟩ := back.out
        exact { back with out := ⟨error, value.trans rules, out⟩ }
  same := states.same

/-- The view of a program that keeps no answers. -/
def noAnswers (G : Program) : DeploymentView where
  holds _ ds := ds = []
  cost := G.fee
  deep := G.deep

/-- The contract without maps is a special case. -/
theorem Deployment.on (state : Deployment G S chain node id rule) :
    DeploymentOn G S (noAnswers G) chain node id rule where
  state r f m fs ds holds ready _ _ spill at0 at3 at1 := by
    obtain rfl : ds = [] := holds
    exact (state.state r f m fs ready spill at0 at3 at1).mono fun t back => by
      obtain ⟨error, value⟩ := back.out
      exact { back with out := ⟨error, value, [], rfl, fun _ mem => (nomatch mem)⟩ }
  same holds _ := holds

end BtcLean.Impl.ISA.X86.Go
