import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.Symbolic.Limbs
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The size of a 256-bit number in Core on x86-64

  The function looks for the highest word that is not zero and then for the
  highest bit of this word.

  Checked claims:
  * `leads_uintBits`: the function returns the position of the highest bit plus
    one, and zero for the number zero.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {j n x : Nat}

private theorem size_top {x n : Nat} (lt : x < 2 ^ (n + 1)) (bit : x / 2 ^ n % 2 ≠ 0) :
    Nat.size x = n + 1 := by
  apply Nat.le_antisymm (Nat.size_le.mpr lt)
  rw [Nat.succ_le_iff, Nat.lt_size]
  by_contra less
  exact bit (by rw [Nat.div_eq_of_lt (Nat.lt_of_not_le less)])

private theorem size_less {x n : Nat} (lt : x < 2 ^ (n + 1)) (bit : x / 2 ^ n % 2 = 0) :
    x < 2 ^ n := by
  have few : x / 2 ^ n < 2 := by rwa [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']
  refine (Nat.div_eq_zero_iff_lt (by positivity)).mp ?_
  generalize x / 2 ^ n = y at few bit
  omega

private theorem down (h : n + 1 < 2 ^ 32) :
    BitVec.ofNat 32 (n + 1) - 1#32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_small32 h, toNat_small32 (by omega), BitVec.toNat_ofNat]
  omega

private theorem zero_iff (h : x < 2 ^ 32) : BitVec.ofNat 32 x = 0#32 ↔ x = 0 := by
  rw [← BitVec.toNat_inj, toNat_small32 h]
  rfl

private theorem last (h : n + 1 < 2 ^ 32) : BitVec.ofNat 32 (n + 1) = 1#32 ↔ n = 0 := by
  rw [← BitVec.toNat_inj, toNat_small32 h, BitVec.toNat_ofNat]
  omega

private theorem bit_clear (hx : x < 2 ^ 32) :
    (BitVec.ofNat 32 x).getLsbD n = false ↔ x / 2 ^ n % 2 = 0 := by
  rw [BitVec.getLsbD, toNat_small32 hx, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  omega

private theorem below_zero (hx : x < 2 ^ 32) : (BitVec.ofNat 32 x).toInt < 0 ↔ 2 ^ 31 ≤ x := by
  rw [BitVec.toInt_eq_toNat_cond, toNat_small32 hx]
  split_ifs <;> omega

private theorem place (hj : j < 8) (hn : n < 32) :
    ((BitVec.ofNat 64 n + ((BitVec.ofNat 32 j <<< 5).setWidth 64 + 1#64)).setWidth 32).setWidth 64 =
      BitVec.ofNat 64 (32 * j + (n + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [wide_toNat, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, wide_toNat,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_small32 (by omega), toNat_small (by omega),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem place_first (hj : j < 8) :
    (((BitVec.ofNat 32 j <<< 5).setWidth 64 + 1#64).setWidth 32).setWidth 64 =
      BitVec.ofNat 64 (32 * j + 1) := by
  have := place (n := 0) hj (by decide)
  rwa [BitVec.zero_add] at this

/-- The registers and the frame of both loops. -/
private structure Held (fs : Word) (r : Nat → Word) (m : Memory) (j : Nat) (u : Nat → Word)
    (heap : Memory) : Prop where
  u0 : u 0 = BitVec.ofNat 64 j
  u4 : u 4 = r 4 - 24#64
  kept : Keeps [3, 5, 12, 13, 14, 15, 48] u r
  sg : readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 4 - 24#64, 24)] m heap

section
variable {u : Nat → Word} {g : Flags} {heap : Memory}
  (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
  (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
  (one : Shown (reads p) 4 (r 7, 32)) (gap : Apart (r 4 - 24#64, 24) (r 7, 32))
  (code : Linked p CoreUintAMD64.image heap)
  (held : Held fs r m j u heap)

include host link df stack top one gap code held

set_option maxRecDepth 65536 in
omit one gap in
/-- The search for the highest bit of a word. -/
private theorem inner (lt : j < 8) (size : Nat.size (number m (r 7) 32) = 32 * j + Nat.size x)
    (some : x ≠ 0) (low : 0 < n) (high : n < 32) (less : x < 2 ^ n)
    (u2 : u 2 = BitVec.ofNat 64 x) (u1 : u 1 = BitVec.ofNat 64 n) :
    Leads p lib ⟨coreAMD64UintBitsBase + 80#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64UintBitsBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        q 0 = BitVec.ofNat 64 (Nat.size (number m (r 7) 32))) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  induction n generalizing u g with
  | zero => omega
  | succ n ih =>
    obtain ⟨u0, u4, kept, sg, changes⟩ := held
    have code' := code .uintBits
    x_run code'
    rw [narrow_ofNat, down (by omega), wide_small (by omega)]
    simp only [last (show n + 1 < 2 ^ 32 by omega)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · subst h
      obtain rfl : x = 1 := by omega
      x_run code'
      x_run code'
      x_return
      rw [narrow_ofNat, place_first lt, size]
      rfl
    · have fits : 2 ^ (n + 1) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
      x_run code' 80
      rw [narrow_ofNat, narrow_ofNat, toNat_small32 (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [bit_clear (show x < 2 ^ 32 by omega)]
      refine leads_branch (fun h => ?_) fun h => ?_
      · exact ih (by constructor <;> x_fact) (by omega) (by omega) (size_less less h)
          (by x_fact) (by x_fact)
      · x_run code'
        x_run code'
        x_return
        rw [size, size_top less h, narrow_ofNat, place lt (by omega)]

set_option maxRecDepth 65536 in
omit one gap in
/-- The highest word was found. -/
private theorem found (lt : j < 8) (zeros : ∀ i, j < i → i < 8 → limb m (r 7) i = 0)
    (some : limb m (r 7) j ≠ 0) (u2 : u 2 = BitVec.ofNat 64 (limb m (r 7) j)) :
    Leads p lib ⟨coreAMD64UintBitsBase + 72#64, u,
        bits ((BitVec.ofNat 64 (limb m (r 7) j)).setWidth 32), heap, fs⟩
      (Returned saved ⟨coreAMD64UintBitsBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        q 0 = BitVec.ofNat 64 (Nat.size (number m (r 7) 32))) := by
  have inner := fun j u g heap x n => @inner p lib fs m r f j n x u g heap host link df stack top
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have size := total_size lt (fun i _ => limb_lt m (r 7) i) some zeros
  rw [← number_words] at size
  have word := limb_lt m (r 7) j
  obtain ⟨u0, u4, kept, sg, changes⟩ := held
  have code' := code .uintBits
  x_run code' 80
  rw [narrow_ofNat]
  simp only [below_zero word]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have top : Nat.size (limb m (r 7) j) = 32 := size_top (n := 31) word (by omega)
    x_run code'
    x_run code'
    x_return
    rw [size, top, narrow_ofNat]
    exact place lt (by decide)
  · x_run code' 80
    exact inner j _ _ _ (limb m (r 7) j) 31 code (by constructor <;> x_fact) lt size some
      (by decide) (by decide) (by omega) (by x_fact) (by x_fact)

set_option maxRecDepth 65536 in
/-- The search for the highest word. -/
private theorem outer (lt : j < 8) (zeros : ∀ i, j < i → i < 8 → limb m (r 7) i = 0)
    (u7 : u 7 = r 7) :
    Leads p lib ⟨coreAMD64UintBitsBase + 32#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64UintBitsBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        q 0 = BitVec.ofNat 64 (Nat.size (number m (r 7) 32))) := by
  have found := fun j u heap => @found p lib fs m r f j u heap host link df stack top
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  induction j generalizing u g with
  | zero =>
    obtain ⟨u0, u4, kept, sg, changes⟩ := held
    have code' := code .uintBits
    have same : readLE m (r 7) 4 = BitVec.ofNat 64 (limb m (r 7) 0) := by simp [limb]
    x_run code'
    rw [narrow_ofNat, wide_small (limb_lt m (r 7) 0)]
    simp only [zero_iff (limb_lt m (r 7) 0)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · have zero : number m (r 7) 32 = 0 := by
        rw [number_words _ _ 8, total_zeros (j := 1) (by decide) fun j one two => zeros j one two]
        simp [total, h]
      x_run code'
      x_run code'
      x_run code'
      x_return
      rw [zero, h]
      rfl
    · have rest := found 0 (put u 2 (BitVec.ofNat 64 (limb m (r 7) 0))) _ code
        (by constructor <;> x_fact) lt zeros h (by x_fact)
      rwa [narrow_ofNat] at rest
  | succ n ih =>
    obtain ⟨u0, u4, kept, sg, changes⟩ := held
    have code' := code .uintBits
    x_run code'
    rw [shift_two, readLE_limb, narrow_ofNat]
    simp only [zero_iff (limb_lt m (r 7) (n + 1))]
    refine leads_branch (fun h => ?_) fun h => ?_
    · x_run code' 32
      rw [toNat_small (by omega), ite_eq_left (by omega)]
      have less : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
        rw [← sub_literal _ (b := 1) rfl, gap_ge (by omega), Nat.add_sub_cancel]
      refine ih (by constructor <;> x_fact) (by omega) (fun i one two => ?_) (by x_fact)
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt one) with one | rfl
      · exact zeros i one two
      · exact h
    · have rest := found (n + 1) (put u 2 (BitVec.ofNat 64 (limb m (r 7) (n + 1)))) _ code
        (by constructor <;> x_fact) lt zeros h (by x_fact)
      rwa [narrow_ofNat] at rest

end

set_option maxRecDepth 65536 in
/-- The function returns the size of the number at RDI. -/
theorem leads_uintBits (host : Host p lib fs) (code : Linked p CoreUintAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (one : Shown (reads p) 4 (r 7, 32)) (gap : Apart (r 4 - 24#64, 24) (r 7, 32)) :
    Leads p lib ⟨coreAMD64UintBitsBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64UintBitsBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        q 0 = BitVec.ofNat 64 (Nat.size (number m (r 7) 32))) := by
  have loop := fun u g heap => @outer p lib fs m r f 7 u g heap host link df stack top one gap
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .uintBits
  x_run code' 32
  exact loop _ _ _ ‹_› (by constructor <;> x_fact) (by decide) (fun i one two => by omega)
    (by x_fact)

end BtcLean.Impl.ISA.X86.Chain
