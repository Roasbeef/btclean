import BtcLean.Impl.ISA.X86.Chain.Numbers
import BtcLean.Impl.ISA.X86.Chain.SetCompact
import BtcLean.Impl.ISA.X86.Chain.UintBits
import BtcLean.Impl.ISA.X86.Chain.UintShr

/-!
  # The encoding of a target in Core on x86-64

  `GetCompact` writes a 256-bit number as an exponent byte and a mantissa of
  three bytes.

  Checked claims:
  * `leads_getCompact`: the function returns `Consensus.Pow.getCompact` of the
    number.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (flag)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags} {neg : Bool} {t raw size word : Nat}

/-- What the function saved and the registers that it keeps. -/
private structure Frame (fs : Word) (r : Nat → Word) (m : Memory) (neg : Bool)
    (u : Nat → Word) (heap : Memory) : Prop where
  u4 : u 4 = r 4 - 136#64
  u12 : (u 12).setWidth 8 = (flag neg).setWidth 8
  kept : Keeps [13, 14, 15] u r
  forward : Forward u
  s12 : readLE heap (r 4 - 8#64) 8 = r 12
  s5 : readLE heap (r 4 - 16#64) 8 = r 5
  s3 : readLE heap (r 4 - 24#64) 8 = r 3
  sg : readLE heap (r 4 - 32#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 4 - 216#64, 216)] m heap

/-- The value that the function returns. -/
private def Encodes (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (word : Word) :
    State → Prop :=
  Returned saved ⟨coreAMD64GetCompactBase, r, f, m, fs⟩ [(r 4 - 216#64, 216)] fun q _ =>
    q 0 = word

/-- The exponent goes above the mantissa. -/
private theorem pack (small : word < 2 ^ 24) (few : size < 2 ^ 8) :
    BitVec.ofNat 32 size <<< 24 ||| BitVec.ofNat 32 word =
      BitVec.ofNat 32 (size * 2 ^ 24 + word) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, toNat_small32 (by omega), toNat_small32 (by omega),
    toNat_small32 (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
    Nat.two_pow_add_eq_or_of_lt small]

/-- The mantissa without its sign. -/
private theorem mantissa_zero (small : word < 2 ^ 23) (few : size < 2 ^ 8) :
    BitVec.ofNat 32 (size * 2 ^ 24 + word) &&& 8388607#32 = 0#32 ↔ word = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, toNat_small32 (by omega)]
  refine (iff_of_eq (congrArg (· = 0) (Nat.and_two_pow_sub_one_eq_mod _ 23))).trans ?_
  omega

/-- The test of the bit that would be the sign. -/
private theorem top_bit (small : raw < 2 ^ 24) :
    BitVec.ofNat 32 raw &&& 8388608#32 = 0#32 ↔ raw < 2 ^ 23 := by
  rw [show 8388608#32 = BitVec.twoPow 32 23 from rfl, BitVec.and_twoPow, BitVec.getLsbD,
    toNat_small32 (by omega), Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with h
  · have := of_decide_eq_true h
    exact ⟨fun zero => absurd zero (by decide), fun less => by omega⟩
  · have := of_decide_eq_false (Bool.eq_false_iff.mpr h)
    exact ⟨fun _ => by omega, fun _ => rfl⟩

private theorem half (small : raw < 2 ^ 24) :
    (BitVec.ofNat 32 raw >>> 8).setWidth 64 = BitVec.ofNat 64 (raw / 256) := by
  rw [shift_small32 (by omega), wide_small (by omega), show 2 ^ 8 = 256 from rfl]

private theorem more (few : size < 256) :
    ((BitVec.ofNat 64 size).setWidth 32 + 1#32).setWidth 64 = BitVec.ofNat 64 (size + 1) := by
  rw [narrow_ofNat, ← BitVec.ofNat_add, wide_small (by omega)]

/-- The sign bit goes between them. -/
private theorem sign (small : word < 2 ^ 23) (few : size < 2 ^ 8) :
    BitVec.ofNat 32 (size * 2 ^ 24 + word) ||| 8388608#32 =
      BitVec.ofNat 32 (size * 2 ^ 24 + word + 2 ^ 23) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, toNat_small32 (by omega), toNat_small32 (by omega), toNat_small32 (by omega)]
  exact or_bit (t := 23) (by omega)

section
variable (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
  (stack : Owned (reads p) (writes p) 16 (r 4 - 216#64, 216)) (top : Shown (reads p) 8 (r 4, 8))
  (code : Linked p CoreUintAMD64.image heap) (frame : Frame fs r m neg u heap)

include host link stack top code frame

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem leave {w : Word} (u0 : u 0 = w) :
    Leads p lib ⟨coreAMD64GetCompactBase + 260#64, u, g, heap, fs⟩ (Encodes r f m fs w) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u4, u12, kept, forward, s12, s5, s3, sg, changes⟩ := frame
  have code' := code .getCompact
  x_run code'
  x_run code'
  x_return

set_option maxRecDepth 65536 in
/-- The function puts the parts together. -/
private theorem close (u2 : u 2 = BitVec.ofNat 64 word) (u3 : u 3 = BitVec.ofNat 64 size)
    (small : word < 2 ^ 23) (few : size < 2 ^ 8) :
    Leads p lib ⟨coreAMD64GetCompactBase + 233#64, u, g, heap, fs⟩
      (Encodes r f m fs ((BitVec.ofNat 32 (size * 2 ^ 24 + word +
        if neg && word ≠ 0 then 2 ^ 23 else 0)).setWidth 64)) := by
  have leave := fun u g frame w => @leave p lib fs m heap r u f g neg host link stack top code frame
    w
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u4, u12, kept, forward, s12, s5, s3, sg, changes⟩ := frame
  have code' := code .getCompact
  x_run code'
  rw [narrow_ofNat, narrow_ofNat, pack (by omega) few]
  cases neg with
  | false =>
    rw [ite_eq_left (by rw [u12]; rfl)]
    refine leave _ _ (by constructor <;> x_fact) _ ?_
    x_fact
    simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
  | true =>
    rw [ite_eq_right (by rw [u12]; decide)]
    x_run code' 260
    refine leave _ _ (by constructor <;> x_fact) _ ?_
    x_fact
    simp only [mantissa_zero small few]
    by_cases zero : word = 0
    · rw [ite_eq_left zero, ite_eq_right (by simpa using zero), Nat.add_zero,
        show (0#8).setWidth 32 <<< 23 = 0#32 by decide, BitVec.or_zero]
    · rw [ite_eq_right zero, ite_eq_left (by simpa using zero),
        show (1#8).setWidth 32 <<< 23 = 8388608#32 by decide, sign small few]

/-- The state in front of the last part gives the encoding. -/
private theorem encoded (fits : t < 2 ^ 256) (u2 : u 2 = BitVec.ofNat 64 (encodedMantissa t))
    (u3 : u 3 = BitVec.ofNat 64 (encodedSize t)) :
    Leads p lib ⟨coreAMD64GetCompactBase + 233#64, u, g, heap, fs⟩
      (Encodes r f m fs ((getCompact t neg).toBitVec.setWidth 64)) :=
  close host link stack top code frame u2 u3 (encodedMantissa_lt t)
    (by have := (encodedSize_le fits).1; omega)

set_option maxRecDepth 65536 in
/-- The test of the top bit after the shift to the left. -/
private theorem low (fits : t < 2 ^ 256) (u0 : u 0 = BitVec.ofNat 64 (rawMantissa t))
    (u2 : u 2 = BitVec.ofNat 64 (rawMantissa t)) (u3 : u 3 = BitVec.ofNat 64 (byteLength t)) :
    Leads p lib ⟨coreAMD64GetCompactBase + 71#64, u, g, heap, fs⟩
      (Encodes r f m fs ((getCompact t neg).toBitVec.setWidth 64)) := by
  have close := fun u g frame => @encoded p lib fs m heap r u f g neg t host link stack top code
    frame fits
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u4, u12, kept, forward, s12, s5, s3, sg, changes⟩ := frame
  have small := rawMantissa_lt t
  have bytes := byteLength_le fits
  have code' := code .getCompact
  x_run code'
  simp only [narrow_ofNat, top_bit small]
  refine leads_branch (fun h => ?_) fun h => ?_
  · x_run code'
    rw [narrow_ofNat, toNat_small32 (by omega), ite_eq_left (by omega)]
    refine close _ _ (by constructor <;> x_fact) ?_ ?_
    · x_fact
      rw [encodedMantissa, ite_eq_right (by omega)]
    · x_fact
      rw [encodedSize, ite_eq_right (by omega)]
  · x_run code'
    rw [narrow_ofNat, toInt_small32 (by omega), ite_eq_left (by omega)]
    refine close _ _ (by constructor <;> x_fact) ?_ ?_
    · x_fact
      rw [half small, encodedMantissa, ite_eq_left (by omega)]
    · x_fact
      rw [more (by omega), encodedSize, ite_eq_left (by omega)]

set_option maxRecDepth 65536 in
/-- The test of the top bit after the shift to the right. -/
private theorem high (fits : t < 2 ^ 256) (u0 : (u 0).setWidth 32 = BitVec.ofNat 32 (rawMantissa t))
    (u2 : u 2 = BitVec.ofNat 64 (rawMantissa t)) (u3 : u 3 = BitVec.ofNat 64 (byteLength t)) :
    Leads p lib ⟨coreAMD64GetCompactBase + 200#64, u, g, heap, fs⟩
      (Encodes r f m fs ((getCompact t neg).toBitVec.setWidth 64)) := by
  have close := fun u g frame => @encoded p lib fs m heap r u f g neg t host link stack top code
    frame fits
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u4, u12, kept, forward, s12, s5, s3, sg, changes⟩ := frame
  have small := rawMantissa_lt t
  have bytes := byteLength_le fits
  suffices rest : ∀ u g, Frame fs r m neg u heap → u 2 = BitVec.ofNat 64 (encodedMantissa t) →
      u 3 = BitVec.ofNat 64 (encodedSize t) →
      Leads p lib ⟨coreAMD64GetCompactBase + 213#64, u, g, heap, fs⟩
        (Encodes r f m fs ((getCompact t neg).toBitVec.setWidth 64)) by
    have code' := code .getCompact
    x_run code'
    simp only [u0, top_bit small]
    refine leads_branch (fun h => ?_) fun h => ?_
    · refine rest _ _ (by constructor <;> x_fact) ?_ ?_
      · x_fact
        rw [encodedMantissa, ite_eq_right (by omega)]
      · x_fact
        rw [encodedSize, ite_eq_right (by omega)]
    · x_run code' 213
      refine rest _ _ (by constructor <;> x_fact) ?_ ?_
      · x_fact
        rw [narrow_ofNat, half small, encodedMantissa, ite_eq_left (by omega)]
      · x_fact
        rw [more (by omega), encodedSize, ite_eq_left (by omega)]
  intro u g ⟨u4, u12, kept, forward, s12, s5, s3, sg, changes⟩ u2 u3
  have small := encodedMantissa_lt t
  have few := (encodedSize_le fits).1
  have code' := code .getCompact
  x_run code'
  rw [narrow_ofNat, toNat_small32 (by omega), ite_eq_right (by omega)]
  x_run code'
  rw [narrow_ofNat, toInt_small32 (by omega), ite_eq_right (by omega)]
  exact close _ _ (by constructor <;> x_fact) u2 u3

end

set_option maxRecDepth 65536 in
/-- The function encodes the number at RDI. The second argument is the sign. -/
theorem leads_getCompact (host : Host p lib fs) (code : Linked p CoreUintAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 216#64, 216)) (top : Shown (reads p) 8 (r 4, 8))
    (num : Shown (reads p) 4 (r 7, 32)) (gap : Apart (r 4 - 216#64, 216) (r 7, 32))
    (arg : (r 6).setWidth 8 = (flag neg).setWidth 8) :
    Leads p lib ⟨coreAMD64GetCompactBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64GetCompactBase, r, f, m, fs⟩ [(r 4 - 216#64, 216)] fun q _ =>
        q 0 = (getCompact (number m (r 7) 32) neg).toBitVec.setWidth 64) := by
  have fits := number_lt m (r 7) 32
  have low := fun u g heap code frame => @low p lib fs m heap r u f g neg (number m (r 7) 32) host
    link stack top code frame
  have high := fun u g heap code frame => @high p lib fs m heap r u f g neg (number m (r 7) 32)
    host link stack top code frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  generalize whole : number m (r 7) 32 = t at *
  rw [show 256 ^ 32 = 2 ^ 256 by norm_num] at fits
  have few : Nat.size t ≤ 256 := Nat.size_le.mpr fits
  have bytes := byteLength_le fits
  have byte : (((r 6).setWidth 32).setWidth 64).setWidth 8 = (flag neg).setWidth 8 := by
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
      arg]
  have code' := code .getCompact
  x_run code'
  x_call leads_uintBits host code with q heap changes size
  x_run code'
  have sum : (BitVec.ofNat 64 (Nat.size t)).setWidth 32 + 7#32 =
      BitVec.ofNat 32 (Nat.size t + 7) := by rw [narrow_ofNat, ← BitVec.ofNat_add]
  have count : (BitVec.ofNat 32 (Nat.size t + 7) >>> 3).setWidth 64 =
      BitVec.ofNat 64 (byteLength t) := by
    rw [shift_small32 (by omega), wide_small (by omega)]
    rfl
  have some : 31 < Nat.size t + 7 ↔ 3 < byteLength t := by rw [byteLength]; omega
  rw [sum, count, toNat_small32 (by omega)]
  simp only [some]
  refine leads_branch (fun h => ?_) fun h => ?_
  · x_run code'
    x_call leads_uintShr host code with q' next changes' ⟨result, shifted⟩
    have small := rawMantissa_lt t
    have raw : number next (r 4 + 18446744073709551544#64) 32 = rawMantissa t := by
      rw [shifted, number_same (m := m) (a := r 7) (by x_fact) (by x_fact) (by x_fact)
        (by x_fact), whole, narrow_wide, bits_above h (by omega), rawMantissa,
        ite_eq_right (by omega), Nat.pow_mul]
    have ⟨four, _⟩ := number_low (m := next) (a := r 4 + 18446744073709551544#64)
      (by rw [raw]; omega)
    have eight := readLE_small (m := next) (a := r 4 + 18446744073709551544#64)
      (by rw [raw]; omega)
    rw [raw] at four eight
    clear shifted
    have code' := code .getCompact
    x_run code' 200
    refine high _ _ _ code (by constructor <;> x_fact) fits ?_ ?_ (by x_fact)
    · x_fact
      rw [narrow_ofNat]
    · x_fact
      rw [narrow_ofNat, wide_small (by omega)]
  · have small := rawMantissa_lt t
    have raw : rawMantissa t = t * 2 ^ (8 * (3 - byteLength t)) := by
      rw [rawMantissa, ite_eq_left (by omega), Nat.pow_mul]
    have less : t ≤ rawMantissa t := by
      rw [raw]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have eight := readLE_small (m := m) (a := r 7) (by omega)
    rw [whole] at eight
    x_run code' 71
    rw [narrow_ofNat, bits_below (by omega), Nat.mod_eq_of_lt (by omega), shift_left, ← raw,
      narrow_ofNat, wide_small (by omega)]
    exact low _ _ _ code (by constructor <;> x_fact) fits (by x_fact) (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Chain
