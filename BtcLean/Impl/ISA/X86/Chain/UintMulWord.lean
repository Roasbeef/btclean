import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.Symbolic.Limbs
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # Multiplying a 256-bit number by a machine word in Core on x86-64

  The function goes through the eight words from the lowest to the highest and
  keeps the upper half of each product as the carry.

  Checked claims:
  * `leads_uintMulWord`: the function writes the product modulo `2 ^ 256`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}

/-- The sum of a product and a carry in place `i`. -/
private theorem carried {i c b low : Nat} {v : Nat → Nat} (done : low + c * 2 ^ (32 * i) =
    total v i * b) : low + (c + v i * b) % 2 ^ 32 * 2 ^ (32 * i) +
      (c + v i * b) / 2 ^ 32 * 2 ^ (32 * (i + 1)) = total v (i + 1) * b := by
  have pow : 2 ^ (32 * (i + 1)) = 2 ^ 32 * 2 ^ (32 * i) := by rw [← pow_add]; congr 1; omega
  have split := Nat.div_add_mod (c + v i * b) (2 ^ 32)
  rw [total, Nat.add_mul, ← done, pow]
  generalize (c + v i * b) / 2 ^ 32 = up at *
  generalize (c + v i * b) % 2 ^ 32 = rem at *
  have right : low + c * 2 ^ (32 * i) + v i * 2 ^ (32 * i) * b =
      low + (c + v i * b) * 2 ^ (32 * i) := by ring
  rw [right, ← split]
  ring

set_option maxRecDepth 65536 in
private theorem loop (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (num : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 24#64, 24) (r 7, 32))
    (back : Apart (r 4, 8) (r 7, 32))
    {i c b : Nat} (lt : i < 8) {u : Nat → Word} {g : Flags} (small : c < 2 ^ 32) (few : b < 2 ^ 32)
    {heap : Memory} (code : Linked p CoreUintAMD64.image heap)
    (u0 : u 0 = r 7) (u1 : u 1 = r 7 + BitVec.ofNat 64 (4 * i)) (u2 : u 2 = BitVec.ofNat 64 c)
    (u4 : u 4 = r 4 - 24#64) (u6 : u 6 = BitVec.ofNat 64 b) (u9 : u 9 = r 7 + 32#64)
    (kept : Keeps [3, 5, 12, 13, 14, 15, 48] u r)
    (sg : readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8)
    (changes : Changes [(r 7, 32), (r 4 - 24#64, 24)] m heap)
    (rest : ∀ j, i ≤ j → j < 8 → limb heap (r 7) j = limb m (r 7) j)
    (done : total (limb heap (r 7)) i + c * 2 ^ (32 * i) = total (limb m (r 7)) i * b) :
    Leads p lib ⟨coreAMD64UintMulWordBase + 40#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64UintMulWordBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 24#64, 24)]
        fun q heap => q 0 = r 7 ∧
          number heap (r 7) 32 = number m (r 7) 32 * b % 2 ^ 256) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  induction h : 8 - i generalizing i c u g heap with
  | zero => omega
  | succ n ih =>
    have code' := code .uintMulWord
    x_run code'
    have word := limb_lt m (r 7) i
    have product : limb m (r 7) i * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [step_up]
    rw [readLE_limb, rest i le_rfl lt, ← BitVec.ofNat_mul, ← BitVec.ofNat_add] at code ⊢
    rw [upper_half (by omega)]
    have sum : total (limb (storeLE 4 heap (r 7 + BitVec.ofNat 64 (4 * i))
        (((BitVec.ofNat 64 (c + limb m (r 7) i * b)).setWidth 32).setWidth 64)) (r 7)) (i + 1) +
          (c + limb m (r 7) i * b) / 2 ^ 32 * 2 ^ (32 * (i + 1)) =
        total (limb m (r 7)) (i + 1) * b := by
      rw [← carried done, total, total_store _ _ _ (by omega) le_rfl,
        limb_store _ _ _ (by omega) (by omega), ite_eq_left rfl, wide_toNat, BitVec.toNat_setWidth,
        Nat.mod_mod, toNat_small (by omega)]
    by_cases last : i = 7
    · subst last
      rw [ite_eq_left (by simp)]
      have code' := code .uintMulWord
      x_run code'
      x_run code'
      x_return
      refine ⟨trivial, ?_⟩
      rw [number_words _ _ 8, number_words _ _ 8, ← sum, Nat.add_mul_mod_self_right]
      exact (Nat.mod_eq_of_lt (total_lt fun i _ => limb_lt _ _ _)).symm
    · rw [ite_eq_right (by bv_omega)]
      refine ih (i := i + 1) (by omega) (by omega) code ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ sum
        (by omega)
      all_goals try x_fact
      intro j le lt
      rw [limb_store _ _ _ (by omega) (by omega), ite_eq_right (by omega)]
      exact rest j (by omega) lt

set_option maxRecDepth 65536 in
/-- The number at RDI times the word ESI. -/
theorem leads_uintMulWord (host : Host p lib fs) (code : Linked p CoreUintAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (num : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 24#64, 24) (r 7, 32))
    (back : Apart (r 4, 8) (r 7, 32)) :
    Leads p lib ⟨coreAMD64UintMulWordBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64UintMulWordBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 24#64, 24)]
        fun q heap => q 0 = r 7 ∧ number heap (r 7) 32 =
          number m (r 7) 32 * ((r 6).setWidth 32).toNat % 2 ^ 256) := by
  have loop := @loop p lib fs m r f host link df stack top num gap back
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .uintMulWord
  x_run code' 40
  refine loop (i := 0) (c := 0) (by decide) (by decide) (BitVec.isLt _) code ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ (by simp [total])
  all_goals try x_fact
  · rw [BitVec.ofNat_toNat]
  · intro j _ lt
    simp only [limb, readMemory]

end BtcLean.Impl.ISA.X86.Chain
