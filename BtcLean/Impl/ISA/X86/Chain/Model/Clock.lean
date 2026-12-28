import BtcLean.Impl.ISA.X86.Chain.Go.Clock
import BtcLean.Impl.ISA.X86.Chain.Model.Program

/-!
  # A simple clock on x86-64

  The address of the clock object is the time that the clock shows. So each
  theorem about the clock can be used with each time.

  Checked claims:
  * `clock`: the simple library meets the contract of the clock.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain.Model (Grows)
open BtcLean.Impl.ISA.RV64.Go (epoch)
open Go Wide

/-- `AdjustedTime` returns the time that the address in RAX gives. -/
def adjustedTime (s : State) : State :=
  back s (fun k => if k = 0 then 0#64 else if k = 3 then
    BitVec.ofNat 64 ((s.regs 0).toNat % 2 ^ 40 + epoch) else if k = 1 then localZone
      else s.regs k) s.mem

variable {serve : Word → State → State}

/-- The object at `p` shows one time. -/
theorem clock (at_ : serve 0x7b91a0#64 = adjustedTime) (p : Word) :
    Clock (program serve) p (· = p.toNat % 2 ^ 40) where
  adjustedTime S r f m fs ready object := by
    subst object
    exact leads_back at_ rfl ready (Grows.refl.le (Nat.zero_le _)) ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨_, rfl, Nat.mod_lt _ (by decide), rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Chain.Model
