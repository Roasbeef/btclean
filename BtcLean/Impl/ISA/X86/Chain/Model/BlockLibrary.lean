import BtcLean.Impl.ISA.X86.Chain.Go.BlockLibrary
import BtcLean.Impl.ISA.X86.Chain.Model.Program

/-!
  # Small functions of the simple library on x86-64

  Checked claims:
  * `blockLibrary`: the simple library meets the contracts for `memequal` and
    `rand`.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain.Model (Grows)
open Go Wide

/-- `memequal` compares two ranges. -/
def equal (s : State) : State :=
  back s (fun k => if k = 0 then
    if ∀ i < (s.regs 1).toNat, s.mem (s.regs 0 + BitVec.ofNat 64 i) =
      s.mem (s.regs 3 + BitVec.ofNat 64 i) then 1#64 else 0#64 else s.regs k) s.mem

/-- `rand` returns what is in the register. -/
def random (s : State) : State := back s s.regs s.mem

/-- The simple library meets these contracts. -/
theorem blockLibrary {serve : Word → State → State} (eq : serve 0x4037a0#64 = equal)
    (any : serve 0x489700#64 = random) : BlockLibrary (program serve) where
  memequal S r f m fs n ready size small _ _ := by
    refine leads_back eq rfl ready .refl ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
    have : (r 1).toNat = n := by
      rw [size, BitVec.toNat_ofNat]
      omega
    simp only [this, ite_true, OfNat.zero_ne_ofNat, ite_false]
    split <;> rfl
  rand S r f m fs ready :=
    leads_back any rfl ready (Grows.refl.le (Nat.zero_le _)) ⟨rfl, rfl, rfl, rfl, rfl⟩ trivial

end BtcLean.Impl.ISA.X86.Chain.Model
