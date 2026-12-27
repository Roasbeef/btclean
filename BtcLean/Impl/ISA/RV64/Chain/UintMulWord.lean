import BtcLean.Impl.ISA.BlockImages.CoreUintRV64
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.Symbolic.Limbs

/-!
  # Multiplying a 256-bit number by a machine word in Core on RV64

  The function goes through the eight words from the lowest to the highest and
  keeps the upper half of each product as the carry.

  Checked claims:
  * `leads_uintMulWord`: the function writes the product modulo `2 ^ 256`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}

set_option maxRecDepth 65536 in
private theorem loop (host : Host p lib cell m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32))
    (num : Owned p.readable p.writable 4 (r 10, 32)) (gap : Apart (r 2 - 32#64, 32) (r 10, 32))
    {i c b : Nat} (lt : i < 8) {u : Nat → Word} (small : c < 2 ^ 32) (few : b < 2 ^ 32)
    {heap : Memory} (code : Linked p CoreUintRV64.image heap)
    (u2 : u 2 = r 2 - 32#64) (u10 : u 10 = r 10) (u11 : u 11 = BitVec.ofNat 64 b)
    (u12 : u 12 = r 10 + 32#64) (u14 : u 14 = r 10 + BitVec.ofNat 64 (4 * i))
    (u15 : u 15 = BitVec.ofNat 64 c) (u16 : u 16 = cell)
    (kept : Keeps CoreSha.saved u r)
    (s1 : readLE heap (r 2 - 8#64) 8 = r 1)
    (sg : readLE heap (r 2 - 24#64) 8 = readLE m cell 8)
    (changes : Changes [(r 10, 32), (r 2 - 32#64, 32)] m heap)
    (rest : ∀ j, i ≤ j → j < 8 → limb heap (r 10) j = limb m (r 10) j)
    (done : total (limb heap (r 10)) i + c * 2 ^ (32 * i) = total (limb m (r 10)) i * b) :
    Leads p lib ⟨coreRV64UintMulWordBase + 30#64, u, heap⟩
      (Returned ⟨coreRV64UintMulWordBase, r, m⟩ [(r 10, 32), (r 2 - 32#64, 32)] fun q heap =>
        q 10 = r 10 ∧ number heap (r 10) 32 = number m (r 10) 32 * b % 2 ^ 256) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  induction h : 8 - i generalizing i c u heap with
  | zero => omega
  | succ n ih =>
    have code' := code .uintMulWord
    rv_run code'
    have word := limb_lt m (r 10) i
    have product : limb m (r 10) i * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [step_up]
    rw [readLE_limb, rest i le_rfl lt, ← BitVec.ofNat_mul, ← BitVec.ofNat_add] at code ⊢
    rw [upper_half (by omega)]
    have sum : total (limb (storeLE 4 heap (r 10 + BitVec.ofNat 64 (4 * i))
        (BitVec.ofNat 64 (c + limb m (r 10) i * b))) (r 10)) (i + 1) +
          (c + limb m (r 10) i * b) / 2 ^ 32 * 2 ^ (32 * (i + 1)) =
        total (limb m (r 10)) (i + 1) * b := by
      rw [total, total, total_store _ _ _ (by omega) le_rfl,
        limb_store _ _ _ (by omega) (by omega), ite_eq_left rfl, toNat_small (by omega),
        Nat.add_mul, ← done]
      have pow : 2 ^ (32 * (i + 1)) = 2 ^ 32 * 2 ^ (32 * i) := by rw [← pow_add]; congr 1; omega
      have split := Nat.div_add_mod (c + limb m (r 10) i * b) (2 ^ 32)
      rw [pow]
      generalize (c + limb m (r 10) i * b) / 2 ^ 32 = up at *
      generalize (c + limb m (r 10) i * b) % 2 ^ 32 = low at *
      have right : total (limb heap (r 10)) i + c * 2 ^ (32 * i) +
          limb m (r 10) i * 2 ^ (32 * i) * b =
          total (limb heap (r 10)) i + (c + limb m (r 10) i * b) * 2 ^ (32 * i) := by ring
      rw [right, ← split]
      ring
    by_cases last : i = 7
    · subst last
      rw [ite_eq_left (by simp)]
      have code' := code .uintMulWord
      rv_run code'
      rv_run code'
      rv_return
      refine ⟨trivial, ?_⟩
      rw [number_words _ _ 8, number_words _ _ 8, ← sum, Nat.add_mul_mod_self_right]
      exact (Nat.mod_eq_of_lt (total_lt fun i _ => limb_lt _ _ _)).symm
    · rw [ite_eq_right (by bv_omega)]
      refine ih (i := i + 1) (by omega) (by omega) code ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ sum
        (by omega)
      all_goals try rv_fact
      intro j le lt
      rw [limb_store _ _ _ (by omega) (by omega), ite_eq_right (by omega)]
      exact rest j (by omega) lt

set_option maxRecDepth 65536 in
/-- The number at A0 times the word A1. -/
theorem leads_uintMulWord (host : Host p lib cell m) (code : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32))
    (num : Owned p.readable p.writable 4 (r 10, 32)) (gap : Apart (r 2 - 32#64, 32) (r 10, 32)) :
    Leads p lib ⟨coreRV64UintMulWordBase, r, m⟩
      (Returned ⟨coreRV64UintMulWordBase, r, m⟩ [(r 10, 32), (r 2 - 32#64, 32)] fun q heap =>
        q 10 = r 10 ∧ number heap (r 10) 32 =
          number m (r 10) 32 * ((r 11).setWidth 32).toNat % 2 ^ 256) := by
  have loop := @loop p lib cell m r host link stack num gap
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  have code' := code .uintMulWord
  rv_run code' 30
  rw [lower_half]
  refine loop (i := 0) (c := 0) (by decide) (by decide) (BitVec.isLt _) code ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ (by simp [total])
  all_goals try rv_fact
  intro j _ lt
  simp only [limb, readMemory]

end BtcLean.Impl.ISA.RV64.Chain
