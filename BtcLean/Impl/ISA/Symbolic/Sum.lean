import BtcLean.Impl.ISA.Symbolic.Limbs
import BtcLean.Impl.ISA.Symbolic.Number
import BtcLean.Impl.ISA.Symbolic.Words

/-!
  # The addition of two numbers of 256 bits in memory

  The compiler expands the addition into a loop over the eight words. Each
  round adds two words and the carry, and stores the low half of the sum.
  These rules describe the memory between two rounds.

  Checked claims:
  * `Adding.start`, `Adding.step`, `Adding.done`: the loop writes the sum
    modulo `2 ^ 256` over the first number.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)

variable {m heap : Memory} {a b : Word} {i c : Nat}

/-- The words below `i` at `a` hold the sum of the two numbers of the first
memory, and `c` is the carry. The other words are those of the first memory. -/
def Adding (m heap : Memory) (a b : Word) (i c : Nat) : Prop :=
  total (limb heap a) i + c * 2 ^ (32 * i) = total (limb m a) i + total (limb m b) i ∧
    c < 2 ^ 32 ∧ ∀ j, i ≤ j → j < 8 → limb heap a j = limb m a j

/-- Before the first round nothing has changed. -/
theorem Adding.start : Adding m m a b 0 0 := ⟨rfl, by decide, fun _ _ _ => rfl⟩

/-- The word that a round loads from the first number. -/
theorem Adding.load (h : Adding m heap a b i c) (lt : i < 8) :
    readLE heap (a + BitVec.ofNat 64 (4 * i)) 4 = BitVec.ofNat 64 (limb m a i) := by
  rw [readLE_limb, h.2.2 i le_rfl lt]

/-- One round. -/
theorem Adding.step (h : Adding m heap a b i c) (lt : i < 8) :
    Adding m (storeLE 4 heap (a + BitVec.ofNat 64 (4 * i))
      (BitVec.ofNat 64 (c + (limb m a i + limb m b i)))) a b (i + 1)
      ((c + (limb m a i + limb m b i)) / 2 ^ 32) := by
  have small := limb_lt m a i
  have small' := limb_lt m b i
  obtain ⟨done, few, rest⟩ := h
  refine ⟨?_, by omega, fun j le lt => ?_⟩
  · rw [total, total, total, total_store _ _ _ (by omega) le_rfl,
      limb_store _ _ _ (by omega) (by omega), ite_eq_left rfl, toNat_small (by omega),
      carry_step (x := limb m a i + limb m b i) done]
    ring
  · rw [limb_store _ _ _ (by omega) (by omega), ite_eq_right (by omega)]
    exact rest j (by omega) lt

/-- After the last round the sum is complete. -/
theorem Adding.done (h : Adding m heap a b i c) (all : i = 8) :
    number heap a 32 = (number m a 32 + number m b 32) % 2 ^ 256 := by
  subst all
  rw [number_words _ _ 8, number_words _ _ 8, number_words _ _ 8, ← h.1,
    show 32 * 8 = 256 from rfl, Nat.add_mul_mod_self_right]
  exact (Nat.mod_eq_of_lt (total_lt fun i _ => limb_lt _ _ _)).symm

end BtcLean.Impl.ISA.Symbolic
