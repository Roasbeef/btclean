import BtcLean.Impl.ISA.RV64.WideGo

/-!
  # Aligned pointers in memmove on RV64

  memmove uses wide loads and stores only for pointers that are multiples of
  eight.

  Checked claims:
  * The pointers stay multiples of eight for all piece sizes that are.
-/

namespace BtcLean.Impl.ISA.RV64.GoMove

open BtcLean.Impl.Btcd.RiscV (Word)

variable {u v : Nat → Word}

/-- Both pointers are multiples of eight. -/
structure Even (u : Nat → Word) : Prop where
  /-- The pointer into the destination. -/
  dst : (u 10).toNat % 8 = 0
  /-- The pointer into the source. -/
  src : (u 11).toNat % 8 = 0

/-- The pointers stay multiples of eight. -/
theorem Even.move (even : Even u) {e : Word} (v10 : v 10 = u 10 + e) (v11 : v 11 = u 11 + e)
    (mult : Nat.beq (e.toNat % 8) 0 = true) : Even v := by
  have mult := Nat.eq_of_beq_eq_true mult
  have := even.dst
  have := even.src
  constructor
  · rw [v10, BitVec.toNat_add]
    omega
  · rw [v11, BitVec.toNat_add]
    omega

/-- The pointers for a lower piece. -/
theorem Even.back (even : Even u) (c : Nat) (mult : c % 8 = 0) :
    (u 10 - BitVec.ofNat 64 c).toNat % 8 = 0 ∧ (u 11 - BitVec.ofNat 64 c).toNat % 8 = 0 := by
  have := even.dst
  have := even.src
  constructor <;> rw [BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega

/-- The pointers in other registers. -/
theorem Even.same (even : Even u) (v10 : v 10 = u 10) (v11 : v 11 = u 11) : Even v :=
  ⟨v10 ▸ even.dst, v11 ▸ even.src⟩

end BtcLean.Impl.ISA.RV64.GoMove
