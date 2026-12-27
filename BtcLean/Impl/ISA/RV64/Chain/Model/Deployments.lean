import BtcLean.Impl.ISA.RV64.Chain.Go.Deployment
import BtcLean.Impl.ISA.RV64.Chain.Model.Grows

/-!
  # The deployments in the simple library

  Every deployment is active in this program.

  Checked claims:
  * `deployment`: the simple library meets the contract of `deploymentState` for each rule
    that holds.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open Go

/-- `deploymentState` returns the state 3 (active) and no error. -/
def deployed (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then 3#64 else if k = 11 then 0#64 else if k = 12 then 0#64
    else s.regs k, s.mem⟩

/-- The simple library meets the contract. -/
theorem deployment {serve : Word → State → State} (at_ : serve deploymentBase = deployed)
    {S : Given} {chain node id : Word} {active : Prop} (holds : active) :
    Deployment (program serve) S chain node id active where
  state r m _ _ _ _ _ := leads_serve at_ .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl
    ⟨rfl, fun _ => holds, fun _ => by simp⟩)

end BtcLean.Impl.ISA.RV64.Chain.Model
