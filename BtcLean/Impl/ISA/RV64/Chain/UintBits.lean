import BtcLean.Impl.ISA.BlockImages.CoreUintRV64
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.Symbolic.Limbs

/-!
  # The size of a 256-bit number in Core on RV64

  The function looks for the highest word that is not zero and then for the
  highest bit of this word.

  Checked claims:
  * `leads_uintBits`: the function returns the position of the highest bit plus
    one, and zero for the number zero.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}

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

/-- The registers and the frame of both loops. -/
private structure Held (cell : Word) (r : Nat → Word) (m : Memory) (j : Nat) (u : Nat → Word)
    (heap : Memory) : Prop where
  u2 : u 2 = r 2 - 32#64
  u12 : u 12 = cell
  u14 : u 14 = BitVec.ofNat 64 j
  kept : Keeps CoreSha.saved u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  sg : readLE heap (r 2 - 24#64) 8 = readLE m cell 8
  changes : Changes [(r 2 - 32#64, 32)] m heap

section
variable {i j n x : Nat} {u : Nat → Word} {heap : Memory}
  (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
  (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32))
  (one : Shown p.readable 4 (r 10, 32)) (gap : Apart (r 2 - 32#64, 32) (r 10, 32))
  (code : Linked p CoreUintRV64.image heap)
  (held : Held cell r m j u heap)

include host link stack one gap code held

omit one gap in
set_option maxRecDepth 65536 in
/-- The search for the highest bit of a word. -/
private theorem inner (lt : j < 8) (top : Nat.size (number m (r 10) 32) = 32 * j + Nat.size x)
    (some : x ≠ 0) (low : 0 < n) (high : n < 32) (less : x < 2 ^ n)
    (u10 : u 10 = (BitVec.ofNat 32 x).signExtend 64) (u15 : u 15 = BitVec.ofNat 64 n) :
    Leads p lib ⟨coreRV64UintBitsBase + 62#64, u, heap⟩
      (Returned ⟨coreRV64UintBitsBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        q 10 = BitVec.ofNat 64 (Nat.size (number m (r 10) 32))) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    obtain ⟨u2, u12, u14, kept, s1, sg, changes⟩ := held
    have code' := code .uintBits
    rv_run code'
    rw [count_down (by omega)]
    simp only [ofNat_same (show n < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · subst h
      have : x = 1 := by omega
      subst this
      rv_run code'
      rv_run code'
      rv_return
      rw [narrow_ofNat, shift_five (by omega), count_up (a := 32 * j) (b := 1) (by omega), top]
      rfl
    · have fits : 2 ^ (n + 1) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
      rv_run code'
      rw [shift_amount (by omega)]
      simp only [bit_zero, toNat_small32 (show x < 2 ^ 32 by omega)]
      refine leads_branch (fun h => ?_) fun h => ?_
      · exact ih (by constructor <;> rv_fact) (by omega) (by omega) (size_less less h)
          (by rv_fact) (by rv_fact)
      · rv_run code'
        rv_run code'
        rv_return
        rw [top, size_top less h, narrow_ofNat, shift_five (by omega), count_up (by omega),
          count_up (b := 1) (by omega), Nat.add_assoc]

omit one gap in
set_option maxRecDepth 65536 in
/-- The highest word was found. -/
private theorem found (lt : j < 8) (zeros : ∀ i, j < i → i < 8 → limb m (r 10) i = 0)
    (some : limb m (r 10) j ≠ 0)
    (u10 : u 10 = (BitVec.ofNat 32 (limb m (r 10) j)).signExtend 64) :
    Leads p lib ⟨coreRV64UintBitsBase + 54#64, u, heap⟩
      (Returned ⟨coreRV64UintBitsBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        q 10 = BitVec.ofNat 64 (Nat.size (number m (r 10) 32))) := by
  have inner := fun j u heap x n => @inner p lib cell m r j n x u heap host link stack
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  have size := total_size lt (fun i _ => limb_lt m (r 10) i) some zeros
  rw [← number_words] at size
  have word := limb_lt m (r 10) j
  obtain ⟨u2, u12, u14, kept, s1, sg, changes⟩ := held
  have code' := code .uintBits
  rv_run code'
  simp only [sign_zero, toNat_small32 word]
  refine leads_branch (fun h => ?_) fun h => ?_
  · rv_run code' 62
    exact inner j _ _ (limb m (r 10) j) 31 code (by constructor <;> rv_fact) lt size some
      (by decide) (by decide) h (by rv_fact) (by rv_fact)
  · have top : Nat.size (limb m (r 10) j) = 32 := size_top (n := 31) word (by omega)
    rv_run code'
    rv_run code'
    rv_return
    rw [size, top, narrow_ofNat, shift_five (by omega), count_up (b := 31) (by omega),
      count_up (b := 1) (by omega)]

set_option maxRecDepth 65536 in
/-- The search for the highest word. -/
private theorem outer (lt : j < 8) (zeros : ∀ i, j < i → i < 8 → limb m (r 10) i = 0)
    (u15 : u 15 = r 10 + BitVec.ofNat 64 (4 * j)) (u13 : u 13 = 18446744073709551615#64) :
    Leads p lib ⟨coreRV64UintBitsBase + 26#64, u, heap⟩
      (Returned ⟨coreRV64UintBitsBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        q 10 = BitVec.ofNat 64 (Nat.size (number m (r 10) 32))) := by
  have found := fun j u heap => @found p lib cell m r j u heap host link stack
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  induction j generalizing u with
  | zero =>
    obtain ⟨u2, u12, u14, kept, s1, sg, changes⟩ := held
    have code' := code .uintBits
    have same : readLE m (r 10) 4 = BitVec.ofNat 64 (limb m (r 10) 0) := by simp [limb]
    rv_run code'
    rw [narrow_ofNat]
    simp only [signed_zero (limb_lt m (r 10) 0)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · have zero : number m (r 10) 32 = 0 := by
        rw [number_words _ _ 8, total_zeros (j := 1) (by decide) fun j one two => zeros j one two]
        simp [total, h]
      rv_run code'
      rv_run code'
      rv_run code'
      rv_return
      rw [zero, h]
      rfl
    · exact found 0 _ _ code (by constructor <;> rv_fact) lt zeros h (by rv_fact)
  | succ n ih =>
    obtain ⟨u2, u12, u14, kept, s1, sg, changes⟩ := held
    have code' := code .uintBits
    rv_run code'
    rw [readLE_limb, narrow_ofNat]
    simp only [signed_zero (limb_lt m (r 10) (n + 1))]
    refine leads_branch (fun h => ?_) fun h => ?_
    · rv_run code' 26
      rw [count_down (by omega), down_four]
      have more : BitVec.ofNat 64 n ≠ 18446744073709551615#64 := fun eq => by
        have := congrArg BitVec.toNat eq
        rw [toNat_small (by omega), BitVec.toNat_ofNat] at this
        omega
      rw [ite_eq_right more]
      refine ih (by constructor <;> rv_fact) (by omega) (fun i one two => ?_) (by rv_fact)
        (by rv_fact)
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt one) with one | rfl
      · exact zeros i one two
      · exact h
    · exact found (n + 1) _ _ code (by constructor <;> rv_fact) lt zeros h (by rv_fact)

end

set_option maxRecDepth 65536 in
/-- The function returns the size of the number at A0. -/
theorem leads_uintBits (host : Host p lib cell m) (code : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32))
    (one : Shown p.readable 4 (r 10, 32)) (gap : Apart (r 2 - 32#64, 32) (r 10, 32)) :
    Leads p lib ⟨coreRV64UintBitsBase, r, m⟩
      (Returned ⟨coreRV64UintBitsBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        q 10 = BitVec.ofNat 64 (Nat.size (number m (r 10) 32))) := by
  have loop := fun u heap => @outer p lib cell m r 7 u heap host link stack one gap
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  have code' := code .uintBits
  rv_run code' 26
  exact loop _ _ ‹_› (by constructor <;> rv_fact) (by decide) (fun i one two => by omega)
    (by rv_fact) (by rv_fact)

end BtcLean.Impl.ISA.RV64.Chain
