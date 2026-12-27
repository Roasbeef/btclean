import BtcLean.Impl.ISA.RV64.Chain.Go.BigAt
import BtcLean.Impl.ISA.RV64.Chain.Model.Digits
import BtcLean.Impl.ISA.RV64.Chain.Model.Layout

/-!
  # Any natural number as a big integer in memory

  Checked claims:
  * `Holds.words` and `Holds.big`: the bytes of `bigBytes` satisfy `BigAt`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- A `big.Int` at `a` with the value `v`. Its words follow it. -/
def bigBytes (a v : Nat) : List (BitVec 8) :=
  le 1 0 ++ (le 7 0 ++ (sliceBytes (a + 32) (digits v) ++ le (8 * digits v) v))

variable {S : Given} {a v : Nat} {serve : Word → Btcd.RiscV.State → Btcd.RiscV.State}

/-- A big integer of at most 64 words. -/
theorem Holds.words (h : Holds S a (bigBytes a v)) (even : a % 8 = 0) (few : digits v ≤ 64) :
    BigAt (program serve) S (BitVec.ofNat 64 a) (BitVec.ofNat 64 (a + 32)) (digits v) (digits v)
      v := by
  have h1 := h.right.right
  have h2 := h1.right
  simp only [sliceBytes, List.length_append, le_length, Nat.add_assoc, Nat.reduceAdd] at h1 h2
  have room := h.1
  have size : (bigBytes a v).length = 32 + 8 * digits v := by
    simp only [bigBytes, List.length_append, le_length, sliceBytes_length]
    omega
  have three := h1.left.right.right.number (by decide) (by omega)
  obtain ⟨data, slice⟩ := h1.left.slice (by omega) (by omega)
  have bytes i (lt : i < 8 * digits v) :
      S.start (BitVec.ofNat 64 (a + 32) + BitVec.ofNat 64 i) = BitVec.ofNat 8 (v / 256 ^ i) := by
    rw [← BitVec.ofNat_add, (h2.2 i (by rwa [le_length])).2]
    simp only [le, List.getElem_map, List.getElem_range]
    rw [Nat.shiftRight_eq_div_pow, pow_mul, show 2 ^ 8 = 256 from rfl]
  refine ⟨h.shown even (by omega), ?_, h.within (by omega), ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, few⟩
  · exact h2.shown (by omega) (by rw [le_length])
  · exact h2.within (by rw [le_length])
  · rw [ite_eq_right (by omega)]
    exact h.left.number (by decide) (by decide)
  · rw [← BitVec.ofNat_add]
    exact data
  · have := slice.len
    rw [← BitVec.ofNat_add] at this ⊢
    exact this
  · rw [← BitVec.ofNat_add]
    simpa only [le_length, Nat.add_assoc, Nat.reduceAdd] using three
  · exact digits_limbs (by omega) bytes

/-- A big integer up to 2 ^ 256. -/
theorem Holds.big (h : Holds S a (bigBytes a v)) (even : a % 8 = 0) (small : v ≤ 2 ^ 256) :
    BigAt (program serve) S (BitVec.ofNat 64 a) (BitVec.ofNat 64 (a + 32)) (digits v) (digits v)
      v := by
  refine h.words even ?_
  have : Nat.size v ≤ 257 := (Nat.size_le_size small).trans_eq Nat.size_pow
  unfold digits
  omega

end BtcLean.Impl.ISA.RV64.Chain.Model
