import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.DeploymentView
import BtcLean.Impl.ISA.X86.Chain.Go.Deployment

/-!
  # Repeated questions about a deployment on x86-64

  `deploymentState` keeps its answers in maps and takes the lock of the block index. The
  structure of this file says what stays true between two calls. The theorem
  `deploymentStates` proves it from the code. The structure with the same name for RV64 says
  the same.

  Checked claims: none. This module states a contract.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Able ChainAt DeploymentView Fresh Given)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- For the chain at this address, the deployment `id` is active in the block after the headers
`l` exactly if `active id l` holds. The block index has to know these headers, see `known`. -/
structure DeploymentStates (G : Program) (S : Given) (D : DeploymentView) (chain : Word)
    (known : List BlockHeader → Prop) (active : Word → List BlockHeader → Prop) : Prop where
  /-- Only the ranges of the maps and the lock matter. -/
  same : ∀ {m m' ds}, D.holds m ds → (∀ s ∈ ds, Same s m m') → D.holds m' ds
  /-- The call. RBX has the last block of the chain. -/
  state : ∀ (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (ds : List (Word × Nat))
      (l : List BlockHeader),
    r 0 = chain → ChainAt G.base S (r 3) l → known l → (r 1).toNat < 5 → D.holds m ds →
    Ready G S r m [(r 4 + 8#64, 24)] ds D.deep D.cost → (∀ s ∈ ds, Able G.base S s) →
    (∀ s ∈ ds, Away s [(r 4, 8)]) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24) →
    Leads G.p G.lib ⟨deploymentBase, r, f, m, fs⟩
      (Returned G ⟨deploymentBase, r, f, m, fs⟩ ((r 4 + 8#64, 24) :: ds) D.cost fun q heap =>
        q 3 = 0#64 ∧ ((q 0).setWidth 8 = 3#8 ↔ active (r 1) l) ∧
          ∃ ds', D.holds heap ds' ∧ ∀ s ∈ ds', Fresh G.base m heap ds s)

end BtcLean.Impl.ISA.X86.Go
