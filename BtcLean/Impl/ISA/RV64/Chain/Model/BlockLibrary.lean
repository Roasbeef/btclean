import BtcLean.Impl.ISA.RV64.Chain.Go.BlockLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.Grows

/-!
  # Small functions of the simple library

  Checked claims:
  * `blockLibrary`: the simple library meets the contracts for `memequal` and
    `rand`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open Go Wide

/-- `memequal` compares two ranges. -/
def equal (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then
    if ∀ i < (s.regs 12).toNat, s.mem (s.regs 10 + BitVec.ofNat 64 i) =
      s.mem (s.regs 11 + BitVec.ofNat 64 i) then 1#64 else 0#64 else s.regs k, s.mem⟩

/-- `rand` returns what is in the register. -/
def random (s : State) : State := ⟨s.regs 1, s.regs, s.mem⟩

/-- The simple library meets these contracts. -/
theorem blockLibrary {serve : Word → State → State} (eq : serve 0x12570#64 = equal)
    (any : serve 0x7ccc0#64 = random) : BlockLibrary (program serve) where
  memequal S r m n _ size small _ _ := by
    refine leads_serve eq .refl (Grows.refl.returned rfl rfl ?_)
    have : (r 12).toNat = n := by
      rw [size, BitVec.toNat_ofNat]
      omega
    simp only [this, ite_true]
  rand S r m _ := leads_serve any .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl trivial)

end BtcLean.Impl.ISA.RV64.Chain.Model
