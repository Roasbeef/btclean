import BtcLean.Impl.ISA.RV64.Chain.Go.Big
import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # A cleared big integer of Go

  A `big.Int` with 32 zero bytes is the integer zero. It has no slice.

  Checked claims:
  * `Big.of_zeros`: cleared memory is the integer zero.
  * `NewBig.zero`: a function that returns new, cleared memory returns zero.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {m heap : Memory} {a : Word}

/-- Cleared memory is the integer zero. -/
theorem Big.of_zeros (h : Zeros heap a 32) : Big heap a 0 0 0 0 := by
  have part : ∀ i n, i + n ≤ 32 → n ≤ 8 → readLE heap (a + BitVec.ofNat 64 i) n = 0#64 := by
    intro i n le small
    have zeros : Zeros heap (a + BitVec.ofNat 64 i) n := fun j lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h _ (by omega)
    exact BitVec.eq_of_toNat_eq ((readLE_toNat _ _ small).trans zeros.number)
  refine ⟨?_, part 8 8 (by decide) le_rfl, part 16 8 (by decide) le_rfl,
    part 24 8 (by decide) le_rfl, Limbs.nil _ _⟩
  have := part 0 1 (by decide) (by decide)
  rw [BitVec.add_zero] at this
  exact this

/-- New, cleared memory is a new integer with the value zero. -/
theorem NewBig.zero (fresh : Fresh G m heap [] (a, 32))
    (obj : Owned G.p.readable G.p.writable 8 (a, 32)) (zeros : Zeros heap a 32) :
    NewBig G m heap a 0 :=
  ⟨0#64, 0, 0, fresh, fun _ hit => absurd hit (Nat.not_lt_zero _), obj, owned_empty 8,
    fun _ _ hit => absurd hit (Nat.not_lt_zero _), Big.of_zeros zeros, by decide⟩

end BtcLean.Impl.ISA.RV64.Go
