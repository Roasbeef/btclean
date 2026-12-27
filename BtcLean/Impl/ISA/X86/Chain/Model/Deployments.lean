import BtcLean.Impl.ISA.X86.Chain.Go.Deployment
import BtcLean.Impl.ISA.X86.Chain.Model.Program

/-!
  # The deployments in the simple library on x86-64

  Every deployment is active in this program.

  Checked claims:
  * `deployment`: the simple library meets the contract of `deploymentState` for each rule
    that holds.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain.Model (Grows)
open BtcLean.Impl.ISA.RV64.Go (Given)
open Go Wide

/-- `deploymentState` returns the state 3 (active) and no error. -/
def deployed (s : State) : State :=
  back s (fun k => if k = 0 then 3#64 else if k = 3 then 0#64 else if k = 1 then 0#64
    else s.regs k) s.mem

/-- The simple library meets the contract. -/
theorem deployment {serve : Word → State → State} (at_ : serve deploymentBase = deployed)
    {S : Given} {chain node id : Word} {active : Prop} (holds : active) :
    Deployment (program serve) S chain node id active where
  state r f m fs ready _ _ _ _ :=
    leads_back at_ rfl ready (Grows.refl.le (Nat.zero_le _)) ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨rfl, fun _ => holds, fun _ => rfl⟩

end BtcLean.Impl.ISA.X86.Chain.Model
