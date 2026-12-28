import BtcLean.Impl.ISA.RV64.Chain.Go.Clock
import BtcLean.Impl.ISA.RV64.Chain.Model.Grows

/-!
  # A simple clock

  The address of the clock object is the time that the clock shows. So each
  theorem about the clock can be used with each time.

  Checked claims:
  * `clock`: the simple library meets the contract of the clock.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open Go

/-- `AdjustedTime` returns the time that the address X10 gives. -/
def adjustedTime (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then 0#64 else if k = 11 then
    BitVec.ofNat 64 ((s.regs 10).toNat % 2 ^ 40 + epoch) else if k = 12 then localZone
      else s.regs k, s.mem⟩

variable {serve : Word → State → State}

/-- The object at `p` shows one time. -/
theorem clock (at_ : serve 0x2ec510#64 = adjustedTime) (p : Word) :
    Clock (program serve) p (· = p.toNat % 2 ^ 40) where
  adjustedTime S r m ready object := by
    subst object
    exact leads_serve at_ .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl
      ⟨_, rfl, Nat.mod_lt _ (by decide), rfl, rfl, rfl⟩)

end BtcLean.Impl.ISA.RV64.Chain.Model
