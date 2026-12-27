import BtcLean.Impl.ISA.RV64.Chain.SetCompact
import BtcLean.Impl.ISA.RV64.Chain.UintBits
import BtcLean.Impl.ISA.RV64.Chain.UintShr

/-!
  # The encoding of a target in Core on RV64

  `GetCompact` writes a 256-bit number as an exponent byte and a mantissa of
  three bytes.

  Checked claims:
  * `leads_getCompact`: the function returns `Consensus.Pow.getCompact` of the
    number.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {u : Nat → Word} {heap : Memory} {post : State → Prop} {neg : Bool} {raw size : Nat}

/-- What the function saved and the registers that it keeps. -/
private structure Frame (cell : Word) (r : Nat → Word) (m : Memory) (neg : Bool)
    (u : Nat → Word) (heap : Memory) : Prop where
  u2 : u 2 = r 2 - 160#64
  u9 : u 9 = flag neg
  u20 : u 20 = cell
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  sg : readLE heap (r 2 - 56#64) 8 = readLE m cell 8
  changes : Changes [(r 2 - 4352#64, 4352)] m heap

/-- The exponent goes above the mantissa. -/
private theorem pack {size word : Nat} (small : word < 2 ^ 24) (few : size < 2 ^ 8) :
    (BitVec.ofNat 64 word ||| ((BitVec.ofNat 64 size).setWidth 32 <<< 24).signExtend 64).setWidth
      32 = BitVec.ofNat 32 (size * 2 ^ 24 + word) := by
  rw [BitVec.setWidth_or, narrow_signed, narrow_ofNat, narrow_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, toNat_small32 (by omega), toNat_small32 (by omega),
    toNat_small32 (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.or_comm,
    Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt small]

/-- The test of the mantissa for zero. -/
private theorem mantissa_pos {size word : Nat} (small : word < 2 ^ 23) (few : size < 2 ^ 8) :
    0 < ((BitVec.ofNat 32 (size * 2 ^ 24 + word)).signExtend 64 <<< 41).toNat ↔ word ≠ 0 := by
  rw [BitVec.toNat_shiftLeft, toNat_signed, toNat_small32 (by omega), Nat.shiftLeft_eq]
  split_ifs <;> omega

/-- The sign bit goes between them. -/
private theorem sign {size word : Nat} (small : word < 2 ^ 23) (few : size < 2 ^ 8) :
    ((BitVec.ofNat 32 (size * 2 ^ 24 + word)).signExtend 64 ||| 8388608#64).setWidth 32 =
      BitVec.ofNat 32 (size * 2 ^ 24 + word + 2 ^ 23) := by
  rw [BitVec.setWidth_or, narrow_signed, narrow_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, toNat_small32 (by omega), toNat_small32 (by omega), toNat_small32 (by omega)]
  exact or_bit (t := 23) (by omega)

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem leave {word : Word} (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4352#64, 4352))
    (code : Linked p CoreUintRV64.image heap) (frame : Frame cell r m neg u heap)
    (u10 : u 10 = word) :
    Leads p lib ⟨coreRV64GetCompactBase + 270#64, u, heap⟩
      (Returned ⟨coreRV64GetCompactBase, r, m⟩ [(r 2 - 4352#64, 4352)] fun q _ => q 10 = word) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u9, u20, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
  have code' := code .getCompact
  rv_run code'
  rv_run code'
  rv_return

set_option maxRecDepth 65536 in
/-- The function puts the parts together. -/
private theorem close {size word : Nat} (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4352#64, 4352))
    (code : Linked p CoreUintRV64.image heap) (frame : Frame cell r m neg u heap)
    (u10 : u 10 = BitVec.ofNat 64 word) (u18 : u 18 = BitVec.ofNat 64 size)
    (small : word < 2 ^ 23) (few : size < 2 ^ 8) :
    Leads p lib ⟨coreRV64GetCompactBase + 244#64, u, heap⟩
      (Returned ⟨coreRV64GetCompactBase, r, m⟩ [(r 2 - 4352#64, 4352)] fun q _ =>
        q 10 = (BitVec.ofNat 32 (size * 2 ^ 24 + word +
          if neg && word ≠ 0 then 2 ^ 23 else 0)).signExtend 64) := by
  have leave := fun u w => leave (u := u) (word := w) (neg := neg) host link stack code
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u9, u20, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
  have code' := code .getCompact
  rv_run code'
  rw [pack (by omega) few]
  cases neg with
  | false =>
    rw [ite_eq_left (by rfl)]
    refine leave _ _ (by constructor <;> rv_fact) ?_
    rv_fact
    simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
  | true =>
    rw [ite_eq_right (by decide)]
    rv_run code' 270
    simp only [mantissa_pos small few]
    by_cases zero : word = 0
    · refine leave _ _ (by constructor <;> rv_fact) ?_
      rv_fact
      rw [ite_eq_right (by simpa using zero), ite_eq_right (by simpa using zero), Nat.add_zero,
        show ((0#64).setWidth 32 <<< 23).signExtend 64 = 0#64 by decide, BitVec.or_zero,
        narrow_signed]
    · refine leave _ _ (by constructor <;> rv_fact) ?_
      rv_fact
      rw [ite_eq_left zero, ite_eq_left (by simpa using zero),
        show ((1#64).setWidth 32 <<< 23).signExtend 64 = 8388608#64 by decide, sign small few]

/-- The state in front of the last part gives the encoding. -/
private theorem encoded {t : Nat} (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4352#64, 4352)) (fits : t < 2 ^ 256)
    (code : Linked p CoreUintRV64.image heap) (frame : Frame cell r m neg u heap)
    (u10 : u 10 = BitVec.ofNat 64 (encodedMantissa t))
    (u18 : u 18 = BitVec.ofNat 64 (encodedSize t)) :
    Leads p lib ⟨coreRV64GetCompactBase + 244#64, u, heap⟩
      (Returned ⟨coreRV64GetCompactBase, r, m⟩ [(r 2 - 4352#64, 4352)] fun q _ =>
        q 10 = (getCompact t neg).toBitVec.signExtend 64) :=
  close host link stack code frame u10 u18 (encodedMantissa_lt t)
    (by have := (encodedSize_le fits).1; omega)

/-- The test of the bit that would be the sign. -/
private theorem top_bit (small : raw < 2 ^ 24) :
    BitVec.ofNat 64 raw >>> 23 &&& 1#64 = 0#64 ↔ raw < 2 ^ 23 := by
  rw [shift_right (by omega), odd_zero (by omega)]
  omega

/-- What the two paths of the function have in common in front of the test of
the top bit. -/
private structure Raw (cell : Word) (r : Nat → Word) (m : Memory) (neg : Bool) (t : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  code : Linked p CoreUintRV64.image heap
  frame : Frame cell r m neg u heap
  u8 : u 8 = BitVec.ofNat 64 (byteLength t)
  u10 : u 10 = BitVec.ofNat 64 (rawMantissa t)
  u18 : u 18 = BitVec.ofNat 64 (byteLength t)

set_option maxRecDepth 65536 in
/-- The test of the top bit after the shift to the left. -/
private theorem low {t : Nat} (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4352#64, 4352)) (fits : t < 2 ^ 256)
    (now : Raw (p := p) cell r m neg t u heap) :
    Leads p lib ⟨coreRV64GetCompactBase + 84#64, u, heap⟩
      (Returned ⟨coreRV64GetCompactBase, r, m⟩ [(r 2 - 4352#64, 4352)] fun q _ =>
        q 10 = (getCompact t neg).toBitVec.signExtend 64) := by
  have close := fun u heap => encoded (u := u) (heap := heap) (neg := neg) host link stack fits
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨code, frame, u8, u10, u18⟩ := now
  obtain ⟨u2, u9, u20, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
  have small := rawMantissa_lt t
  have bytes := byteLength_le fits
  have code' := code .getCompact
  rv_run code'
  simp only [top_bit small]
  refine leads_branch (fun h => ?_) fun h => ?_
  · rv_run code'
    rw [toNat_small (by omega), ite_eq_left (by omega)]
    refine close _ _ code (by constructor <;> rv_fact) ?_ ?_
    · rv_fact
      rw [encodedMantissa, ite_eq_right (by omega)]
    · rv_fact
      rw [encodedSize, ite_eq_right (by omega)]
  · rv_run code'
    rw [shift_right32 (by omega), toNat_small (by omega),
      ite_eq_left (by omega)]
    refine close _ _ code (by constructor <;> rv_fact) ?_ ?_
    · rv_fact
      rw [encodedMantissa, ite_eq_left (by omega)]
      rfl
    · rv_fact
      rw [encodedSize, ite_eq_left (by omega)]
      exact count_up (by omega)

set_option maxRecDepth 65536 in
/-- The two assertions of the function hold. -/
private theorem bounds {t : Nat} (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4352#64, 4352)) (fits : t < 2 ^ 256)
    (code : Linked p CoreUintRV64.image heap) (frame : Frame cell r m neg u heap)
    (u10 : u 10 = BitVec.ofNat 64 (encodedMantissa t))
    (u18 : u 18 = BitVec.ofNat 64 (encodedSize t)) :
    Leads p lib ⟨coreRV64GetCompactBase + 228#64, u, heap⟩
      (Returned ⟨coreRV64GetCompactBase, r, m⟩ [(r 2 - 4352#64, 4352)] fun q _ =>
        q 10 = (getCompact t neg).toBitVec.signExtend 64) := by
  have close := fun u => encoded (u := u) (neg := neg) host link stack fits code
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u9, u20, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
  have small := encodedMantissa_lt t
  have few := (encodedSize_le fits).1
  have code' := code .getCompact
  rv_run code'
  rw [toNat_small (by omega), ite_eq_right (by omega)]
  rv_run code'
  rw [toInt_small (by omega), ite_eq_right (by omega)]
  exact close _ (by constructor <;> rv_fact) (by rv_fact) (by rv_fact)

set_option maxRecDepth 65536 in
/-- The test of the top bit after the shift to the right. -/
private theorem high {t : Nat} (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4352#64, 4352)) (fits : t < 2 ^ 256)
    (now : Raw (p := p) cell r m neg t u heap) :
    Leads p lib ⟨coreRV64GetCompactBase + 204#64, u, heap⟩
      (Returned ⟨coreRV64GetCompactBase, r, m⟩ [(r 2 - 4352#64, 4352)] fun q _ =>
        q 10 = (getCompact t neg).toBitVec.signExtend 64) := by
  have close := fun u heap => bounds (u := u) (heap := heap) (neg := neg) host link stack fits
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨code, frame, u8, u10, u18⟩ := now
  obtain ⟨u2, u9, u20, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
  have small := rawMantissa_lt t
  have bytes := byteLength_le fits
  have code' := code .getCompact
  rv_run code'
  simp only [top_bit small]
  refine leads_branch (fun h => ?_) fun h => ?_
  · refine close _ _ code (by constructor <;> rv_fact) ?_ ?_
    · rv_fact
      rw [encodedMantissa, ite_eq_right (by omega)]
    · rv_fact
      rw [encodedSize, ite_eq_right (by omega)]
  · rv_run code' 228
    refine close _ _ code (by constructor <;> rv_fact) ?_ ?_
    · rv_fact
      rw [shift_right32 (by omega), encodedMantissa, ite_eq_left (by omega)]
      rfl
    · rv_fact
      rw [encodedSize, ite_eq_left (by omega)]
      exact count_up (by omega)

set_option maxRecDepth 65536 in
/-- The function encodes the number at A0. The second argument is the sign. -/
theorem leads_getCompact (host : Host p lib cell m) (code : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4352#64, 4352))
    (num : Shown p.readable 4 (r 10, 32)) (gap : Apart (r 2 - 4352#64, 4352) (r 10, 32))
    (arg : r 11 = flag neg) :
    Leads p lib ⟨coreRV64GetCompactBase, r, m⟩
      (Returned ⟨coreRV64GetCompactBase, r, m⟩ [(r 2 - 4352#64, 4352)] fun q _ =>
        q 10 = (getCompact (number m (r 10) 32) neg).toBitVec.signExtend 64) := by
  have fits := number_lt m (r 10) 32
  have low := fun u heap => low (u := u) (heap := heap) (neg := neg) (t := number m (r 10) 32)
    host link stack
  have high := fun u heap => high (u := u) (heap := heap) (neg := neg) (t := number m (r 10) 32)
    host link stack
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, _⟩ := host
  have code' := code .getCompact
  rv_run code'
  rv_call leads_uintBits host code with q heap changes size
  rw [number_changes (rs := [(r 2 - 4352#64, 4352)]) (m := m) (by region) (by region)] at size
  have same : number heap (r 10) 32 = number m (r 10) 32 :=
    number_changes (rs := [(r 2 - 4352#64, 4352)]) (by region) (by region)
  generalize whole : number m (r 10) 32 = t at *
  rw [show 256 ^ 32 = 2 ^ 256 by norm_num] at fits
  have few : Nat.size t ≤ 256 := Nat.size_le.mpr fits
  have code' := code .getCompact
  rv_run code'
  rw [← BitVec.ofNat_add, shift_right32 (by omega),
    show (Nat.size t + 7) / 2 ^ 3 = byteLength t from rfl]
  have bytes := byteLength_le fits
  rw [toNat_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have code' := code .getCompact
    rv_run code'
    rv_call leads_copy (n := 32) (al := 4) (be := 4) cover with q' heap' changes' ⟨result', copy'⟩
    have code' := code .getCompact
    rv_run code'
    rw [bytes_up h (by omega)]
    rv_call leads_uintShr host code with q'' last changes'' ⟨result'', shifted⟩
    have part : number last (r 2 + 18446744073709551528#64) 32 = rawMantissa t := by
      have value := copy'.number.trans same
      rw [shifted, value, narrow_ofNat,
        toNat_small32 (by omega), rawMantissa, ite_eq_right (by omega), Nat.pow_mul]
    have code' := code .getCompact
    rv_run code'
    rv_call leads_copy (n := 32) (al := 4) (be := 4) cover with q3 heap3 changes3 ⟨result3, copy3⟩
    have small := rawMantissa_lt t
    have load := readLE_small (by rw [part]; omega)
    rw [part] at load
    have code' := code .getCompact
    rv_run code' 204
    refine high _ _ fits ⟨code, by constructor <;> rv_fact, by rv_fact, ?_, by rv_fact⟩
    rv_fact
    rw [narrow_ofNat, signed_small (by omega)]
  · have small := rawMantissa_lt t
    have raw : rawMantissa t = t * 2 ^ (8 * (3 - byteLength t)) := by
      rw [rawMantissa, ite_eq_left (by omega), Nat.pow_mul]
    have less : t ≤ rawMantissa t := by
      rw [raw]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have ⟨one, two⟩ := number_low (m := m) (a := r 10) (by omega)
    rw [whole] at one
    have code' := code .getCompact
    rv_run code' 84
    refine low _ _ fits ⟨code, by constructor <;> rv_fact, by rv_fact, ?_, by rv_fact⟩
    rv_fact
    rw [bytes_down (by omega), shift_amount64 (by omega), shift_left, ← raw, narrow_ofNat,
      signed_small (by omega)]

end BtcLean.Impl.ISA.RV64.Chain
