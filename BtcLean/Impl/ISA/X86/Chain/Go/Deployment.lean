import BtcLean.Impl.ISA.X86.Chain.Go.Runtime

/-!
  # btcd's answer about a deployment on x86-64

  `deploymentState` gets a block and the number of a deployment. It counts the version bits
  of the blocks before this one and keeps the states in a map. The structure of this file
  is an assumption about it: the function returns the state without an error, and the state
  is 3 (active) exactly if the rules of the deployment hold for the next block.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address of `deploymentState`. -/
abbrev deploymentBase : Word := 0x7c03a0#64

/-- For the chain and the block at these addresses, the deployment `id` is active exactly
if `active` holds. -/
structure Deployment (G : Program) (S : Given) (chain node id : Word) (active : Prop) :
    Prop where
  /-- The call. -/
  state : ∀ (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word),
    Ready G S r m [(r 4 + 8#64, 24)] [] G.deep G.fee →
    Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24) → r 0 = chain → r 3 = node → r 1 = id →
    Leads G.p G.lib ⟨deploymentBase, r, f, m, fs⟩
      (Returned G ⟨deploymentBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] G.fee fun q _ =>
        q 3 = 0#64 ∧ ((q 0).setWidth 8 = 3#8 ↔ active))

end BtcLean.Impl.ISA.X86.Go
