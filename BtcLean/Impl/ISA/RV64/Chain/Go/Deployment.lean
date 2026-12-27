import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime

/-!
  # btcd's answer about a deployment

  `deploymentState` gets a block and the number of a deployment. It counts the version bits
  of the blocks before this one and keeps the states in a map. The structure of this file
  is an assumption about it: the function returns the state without an error, and the state
  is 3 (active) exactly if the rules of the deployment hold for the next block.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address of `deploymentState`. -/
abbrev deploymentBase : Word := 0x2eceb8#64

/-- For the chain and the block at these addresses, the deployment `id` is active exactly
if `active` holds. -/
structure Deployment (G : Program) (S : Given) (chain node id : Word) (active : Prop) :
    Prop where
  /-- The call. -/
  state : ∀ (r : Nat → Word) (m : Memory), Ready G S r m [(r 2 + 8#64, 24)] [] G.deep G.fee →
    Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24) → r 10 = chain → r 11 = node → r 12 = id →
    Leads G.p G.lib ⟨deploymentBase, r, m⟩
      (Returned G ⟨deploymentBase, r, m⟩ [(r 2 + 8#64, 24)] G.fee fun q _ =>
        q 11 = 0#64 ∧ (q 10 &&& 255#64 = 3#64 ↔ active))

end BtcLean.Impl.ISA.RV64.Go
