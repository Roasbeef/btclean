import BtcLean.Consensus.Pow.Compact
import BtcLean.Impl.ISA.RV64.Chain.UintShl

/-!
  # Decoding a compact target in Core on RV64

  SetCompact splits the 32 bits into a size and a word. It writes the shifted
  word and, if the caller passes pointers, the two flags.

  Checked claims:
  * `leads_setCompact`: with pointers to both flags the function writes the
    number, the negative flag and the overflow flag of the rule.
  * `leads_setCompact_plain`: with two null pointers it writes the number.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow (setCompact compactNegative compactOverflow compactSize compactWord)
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r u : Nat → Word}
  {rs : List (Word × Nat)} {Q : Memory → Prop} {bits : UInt32}
  {k n : Nat}

private theorem size_lt (bits : UInt32) : compactSize bits < 256 := by
  have := bits.toBitVec.isLt
  rw [compactSize, ← UInt32.toNat_toBitVec]
  omega

private theorem word_lt (bits : UInt32) : compactWord bits < 2 ^ 23 := by
  have : bits.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  rw [compactWord]
  split_ifs
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) this
  · exact this

private theorem size_word (bits : UInt32) :
    (bits.toBitVec >>> 24).signExtend 64 = BitVec.ofNat 64 (compactSize bits) := by
  have := size_lt bits
  apply BitVec.eq_of_toNat_eq
  rw [toNat_signed, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  rw [compactSize, ← UInt32.toNat_toBitVec] at this ⊢
  split_ifs <;> omega

private theorem word_bits (arg : (r 11).setWidth 32 = bits.toBitVec) :
    r 11 <<< 41 >>> 41 = BitVec.ofNat 64 (bits.toNat % 2 ^ 23) := by
  have low := congrArg BitVec.toNat arg
  rw [BitVec.toNat_setWidth, UInt32.toNat_toBitVec] at low
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, ← low]
  omega

private theorem up (low : 3 < k) (high : k < 256) :
    ((BitVec.ofNat 64 k + 18446744073709551613#64).setWidth 32 <<< 3).signExtend 64 =
      BitVec.ofNat 64 (8 * (k - 3)) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_signed, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  split_ifs <;> omega

private theorem down (low : k ≤ 3) :
    ((3#64 - BitVec.ofNat 64 k).setWidth 32 <<< 3).signExtend 64 =
      BitVec.ofNat 64 (8 * (3 - k)) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_signed, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth,
    BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  split_ifs <;> omega

private theorem cut (small : n < 2 ^ 31) :
    ((BitVec.ofNat 64 n).setWidth 32 >>> k).signExtend 64 = BitVec.ofNat 64 (n / 2 ^ k) := by
  have le : n / 2 ^ k ≤ n := Nat.div_le_self _ _
  rw [narrow_ofNat, ← signed_small (lt_of_le_of_lt le small)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_small32 (by omega),
    toNat_small32 (by omega)]

/-- A number with one nonzero word. -/
private theorem lone {a : Word} (one : readLE m a 4 = BitVec.ofNat 64 n) (small : n < 2 ^ 32)
    (two : readLE m (a + 4#64) 4 = 0#64) (three : readLE m (a + 8#64) 8 = 0#64)
    (four : readLE m (a + 16#64) 8 = 0#64) (five : readLE m (a + 24#64) 8 = 0#64) :
    number m a 32 = n := by
  rw [show 32 = 24 + 8 from rfl, number_split, show 24 = 16 + 8 from rfl, number_split,
    show 16 = 8 + 8 from rfl, number_split, show number m a 8 = number m a (4 + 4) from rfl,
    number_split]
  simp only [← readLE_toNat _ _ (by decide : 4 ≤ 8), ← readLE_toNat _ _ (by decide : 8 ≤ 8), one,
    two, three, four, five, toNat_small (lt_trans small (by decide : 2 ^ 32 < 2 ^ 64))]
  simp

/-- The frame of the function after the prologue. -/
private structure Frame (cell : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  u2 : u 2 = r 2 - 160#64
  u20 : u 20 = r 10
  u22 : u 22 = cell
  kept : Keeps [3, 4, 24, 25, 26, 27] u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  sg : readLE heap (r 2 - 88#64) 8 = readLE m cell 8

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem leave (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4352#64, 4352))
    (code : Linked p CoreUintRV64.image heap) (frame : Frame cell r m u heap)
    (guarded : readLE heap cell 8 = readLE m cell 8)
    (changes : Changes rs m heap) (ok : Q heap) :
    Leads p lib ⟨coreRV64SetCompactBase + 134#64, u, heap⟩
      (Returned ⟨coreRV64SetCompactBase, r, m⟩ rs fun q heap => q 10 = r 10 ∧ Q heap) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u20, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := frame
  have code' := code .setCompact
  rv_run code'
  rv_run code'
  rv_return
  exact ⟨trivial, ok⟩

/-- The state after the number was written. -/
private structure Decoded (cell : Word) (r : Nat → Word) (m : Memory) (bits : UInt32)
    (u : Nat → Word) (heap : Memory) : Prop where
  frame : Frame cell r m u heap
  u8 : u 8 = r 11
  u9 : u 9 = BitVec.ofNat 64 (compactWord bits)
  u18 : u 18 = r 12
  u19 : u 19 = r 13
  u21 : u 21 = BitVec.ofNat 64 (compactSize bits)
  changes : Changes [(r 10, 32), (r 2 - 4352#64, 4352)] m heap
  value : number heap (r 10) 32 = setCompact bits

set_option maxRecDepth 65536 in
/-- The part before the flags. -/
private theorem decode {post : State → Prop} (host : Host p lib cell m)
    (stack : Owned p.readable p.writable 16 (r 2 - 4352#64, 4352))
    (num : Owned p.readable p.writable 4 (r 10, 32))
    (gap : Apart (r 2 - 4352#64, 4352) (r 10, 32))
    (code : Linked p CoreUintRV64.image m) (arg : (r 11).setWidth 32 = bits.toBitVec)
    (small : ∀ u heap, Linked p CoreUintRV64.image heap → Decoded cell r m bits u heap →
      Leads p lib ⟨coreRV64SetCompactBase + 100#64, u, heap⟩ post)
    (large : ∀ u heap, Linked p CoreUintRV64.image heap → Decoded cell r m bits u heap →
      Leads p lib ⟨coreRV64SetCompactBase + 208#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64SetCompactBase, r, m⟩ post := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, _⟩ := host
  have code' := code .setCompact
  rv_run code'
  rw [arg, size_word, word_bits arg, toNat_small (lt_trans (size_lt bits) (by decide))]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have size := size_lt bits
    have word : compactWord bits = bits.toNat % 2 ^ 23 := by
      rw [compactWord, ite_eq_right (by omega)]
    have less : bits.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
    rv_run code'
    rv_call leads_copy (n := 32) (al := 8) (be := 4) cover with q heap changes ⟨result, copy⟩
    have first : number heap (r 10) 32 = compactWord bits := by
      rw [copy.number, word]
      have small : bits.toNat % 2 ^ 23 < 2 ^ 32 := by omega
      apply lone ?_ small <;> simp only [readMemory]
      · rfl
      · rw [BitVec.ushiftRight_zero, narrow_ofNat, wide_small small]
    have code' := code .setCompact
    rv_run code'
    rw [up h size]
    rv_call leads_uintShl host code with q' heap' changes' ⟨result', shifted⟩
    refine large _ _ code ⟨by constructor <;> rv_fact, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try rv_fact
    · rw [word]
    · rw [shifted, first, narrow_ofNat, toNat_small32 (by omega), setCompact,
        ite_eq_right (by omega), Nat.pow_mul]
  · have size := size_lt bits
    have word : compactWord bits = bits.toNat % 2 ^ 23 / 2 ^ (8 * (3 - compactSize bits)) := by
      rw [compactWord, ite_eq_left (by omega), Nat.pow_mul]
    have less : bits.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
    rv_run code'
    rw [down (by omega), shift_amount (by omega), cut (by omega), ← word] at code ⊢
    rv_call leads_copy (n := 32) (al := 8) (be := 4) cover with q heap changes ⟨result, copy⟩
    refine small _ _ code ⟨by constructor <;> rv_fact, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try rv_fact
    rw [copy.number, setCompact, ite_eq_left (by omega)]
    have few : compactWord bits < 2 ^ 32 := by
      rw [word]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    apply lone ?_ few <;> simp only [readMemory]
    · rfl
    · rw [BitVec.ushiftRight_zero, narrow_ofNat, wide_small few]

/-- A flag as the compiler stores it. -/
def flag (b : Bool) : Word := if b then 1#64 else 0#64

private theorem flag_byte (b : Bool) : ((flag b >>> 0).setWidth 8).setWidth 64 = flag b := by
  cases b <;> rfl

private theorem overflow_flag (word : compactWord bits ≠ 0) : flag (compactOverflow bits) =
    if 34 < compactSize bits ∨ 255 < compactWord bits ∧ 33 < compactSize bits ∨
      65535 < compactWord bits ∧ 32 < compactSize bits then 1#64 else 0#64 := by
  simp [flag, compactOverflow, word, or_assoc]

private theorem sign_bit {a : Word} (arg : a.setWidth 32 = bits.toBitVec) :
    a >>> 23 &&& 1#64 = 0#64 ↔ bits.toNat / 2 ^ 23 % 2 = 0 := by
  have low : bits.toNat = a.toNat % 2 ^ 32 := by
    rw [← UInt32.toNat_toBitVec, ← arg, BitVec.toNat_setWidth]
  have bit : (a >>> 23 &&& 1#64).toNat = a.toNat / 2 ^ 23 % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.and_one_is_mod _
  rw [← BitVec.toNat_inj, bit, low]
  change _ = 0 ↔ _
  omega

private theorem negative_flag (word : compactWord bits ≠ 0) : flag (compactNegative bits) =
    if bits.toNat / 2 ^ 23 % 2 = 1 then 1#64 else 0#64 := by
  simp [flag, compactNegative, word]

/-- The number and both flags. -/
private def Written (r : Nat → Word) (bits : UInt32) (heap : Memory) : Prop :=
  number heap (r 10) 32 = setCompact bits ∧ readLE heap (r 12) 1 = flag (compactNegative bits) ∧
    readLE heap (r 13) 1 = flag (compactOverflow bits)

section
variable (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
  (stack : Owned p.readable p.writable 16 (r 2 - 4352#64, 4352))
  (num : Owned p.readable p.writable 4 (r 10, 32)) (neg : Owned p.readable p.writable 1 (r 12, 1))
  (over : Owned p.readable p.writable 1 (r 13, 1))
  (gaps : [(r 2 - 4352#64, 4352), (r 10, 32), (r 12, 1), (r 13, 1)].Pairwise Apart)
  (code : Linked p CoreUintRV64.image heap)

include host link stack num neg over gaps code

set_option maxRecDepth 65536 in
/-- The store of the overflow flag. -/
private theorem finish (frame : Frame cell r m u heap) (u19 : u 19 = r 13)
    (u15 : u 15 = flag (compactOverflow bits))
    (sign : readLE heap (r 12) 1 = flag (compactNegative bits))
    (changes : Changes [(r 10, 32), (r 12, 1), (r 13, 1), (r 2 - 4352#64, 4352)] m heap)
    (value : number heap (r 10) 32 = setCompact bits) :
    Leads p lib ⟨coreRV64SetCompactBase + 130#64, u, heap⟩
      (Returned ⟨coreRV64SetCompactBase, r, m⟩
        [(r 10, 32), (r 12, 1), (r 13, 1), (r 2 - 4352#64, 4352)] fun q heap =>
          q 10 = r 10 ∧ Written r bits heap) := by
  have leave := fun u heap => @leave p lib cell m heap r u
    [(r 10, 32), (r 12, 1), (r 13, 1), (r 2 - 4352#64, 4352)] (Written r bits) host link stack
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u20, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := frame
  have code' := code .setCompact
  rv_run code' 134
  refine leave _ _ code (by constructor <;> rv_fact) (by rv_fact) (by region) ⟨?_, ?_, ?_⟩
  · exact (number_changes (rs := [(r 13, 1)]) (by region) (by region)).trans value
  · simp only [readMemory]
  · simp only [readMemory, flag_byte]

set_option maxRecDepth 65536 in
/-- The size of a nonzero word decides about the overflow. -/
private theorem limits (frame : Frame cell r m u heap) (u19 : u 19 = r 13)
    (u9 : u 9 = BitVec.ofNat 64 (compactWord bits))
    (u21 : u 21 = BitVec.ofNat 64 (compactSize bits))
    (word : compactWord bits ≠ 0) (few : compactSize bits ≤ 34)
    (sign : readLE heap (r 12) 1 = flag (compactNegative bits))
    (changes : Changes [(r 10, 32), (r 12, 1), (r 13, 1), (r 2 - 4352#64, 4352)] m heap)
    (value : number heap (r 10) 32 = setCompact bits) :
    Leads p lib ⟨coreRV64SetCompactBase + 252#64, u, heap⟩
      (Returned ⟨coreRV64SetCompactBase, r, m⟩
        [(r 10, 32), (r 12, 1), (r 13, 1), (r 2 - 4352#64, 4352)] fun q heap =>
          q 10 = r 10 ∧ Written r bits heap) := by
  have finish := fun u => @finish p lib cell m heap r u bits host link stack num neg over gaps code
  have small := word_lt bits
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u20, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := frame
  have code' := code .setCompact
  rv_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · rv_run code' 130
    refine finish _ (by constructor <;> rv_fact) (by rv_fact) ?_ sign changes value
    rw [overflow_flag word, ite_eq_right (by omega)]
    rv_fact
  · rv_run code'
    simp only [ofNat_same (show compactSize bits < 2 ^ 64 by omega)
      (show 34 < 2 ^ 64 by decide)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · rv_run code' 130
      refine finish _ (by constructor <;> rv_fact) (by rv_fact) ?_ sign changes value
      rw [overflow_flag word, ite_eq_left (by omega)]
      rv_fact
    · rv_run code'
      rw [toNat_small (by omega)]
      refine leads_branch (fun h => ?_) fun h => ?_
      · rv_run code' 130
        refine finish _ (by constructor <;> rv_fact) (by rv_fact) ?_ sign changes value
        rw [overflow_flag word, ite_eq_right (by omega)]
        rv_fact
      · rv_run code' 130
        refine finish _ (by constructor <;> rv_fact) (by rv_fact) ?_ sign changes value
        rw [overflow_flag word, put_hit _ _ rfl, BitVec.toNat_add, toNat_small (by omega)]
        refine if_congr ?_ rfl rfl
        change (compactSize bits + 18446744073709551583) % 2 ^ 64 < 1 ↔ _
        omega

set_option maxRecDepth 65536 in
/-- The code after the number: both flags. -/
private theorem flags (d : Decoded cell r m bits u heap)
    (pc : a = coreRV64SetCompactBase + 100#64 ∨ a = coreRV64SetCompactBase + 208#64)
    (negLive : r 12 ≠ 0#64) (overLive : r 13 ≠ 0#64) (arg : (r 11).setWidth 32 = bits.toBitVec) :
    Leads p lib ⟨a, u, heap⟩
      (Returned ⟨coreRV64SetCompactBase, r, m⟩
        [(r 10, 32), (r 12, 1), (r 13, 1), (r 2 - 4352#64, 4352)] fun q heap =>
          q 10 = r 10 ∧ Written r bits heap) := by
  suffices rest : Leads p lib ⟨coreRV64SetCompactBase + 104#64, u, heap⟩
      (Returned ⟨coreRV64SetCompactBase, r, m⟩
        [(r 10, 32), (r 12, 1), (r 13, 1), (r 2 - 4352#64, 4352)] fun q heap =>
          q 10 = r 10 ∧ Written r bits heap) by
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
    obtain ⟨⟨u2, u20, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩, u8, u9, u18, u19,
      u21, changes, value⟩ := d
    have code' := code .setCompact
    rcases pc with rfl | rfl
    · rv_run code' 104
      rw [ite_eq_right negLive]
      exact rest
    · rv_run code' 104
      rw [ite_eq_right negLive]
      exact rest
  have finish := fun u heap => @finish p lib cell m heap r u bits host link stack num neg over gaps
  have limits := fun u heap => @limits p lib cell m heap r u bits host link stack num neg over gaps
  have size := size_lt bits
  have small := word_lt bits
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨⟨u2, u20, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩, u8, u9, u18, u19,
    u21, changes, value⟩ := d
  have code' := code .setCompact
  rv_run code'
  simp only [ofNat_same (show compactWord bits < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
  refine leads_branch (fun word => ?_) fun word => ?_
  · rv_run code'
    rw [ite_eq_right overLive]
    have code' := code .setCompact
    rv_run code' 130
    refine finish _ _ code (by constructor <;> rv_fact) (by rv_fact) ?_ ?_ (by region)
      ((number_changes (rs := [(r 12, 1)]) (by region) (by region)).trans value)
    · rw [show compactOverflow bits = false by simp [compactOverflow, word]]
      exact put_hit _ _ rfl
    · rw [show compactNegative bits = false by simp [compactNegative, word]]
      simp only [readMemory]
      rfl
  rv_run code'
  simp only [sign_bit arg]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have sign : readLE (storeLE 1 heap (r 12) 0#64) (r 12) 1 = flag (compactNegative bits) := by
      rw [negative_flag word, ite_eq_right (by omega)]
      simp only [readMemory]
      rfl
    rv_run code'
    rw [ite_eq_right overLive]
    have code' := code .setCompact
    rv_run code'
    rw [toNat_small (show compactSize bits < 2 ^ 64 by omega)]
    have same := (number_changes (n := 32) (rs := [(r 12, 1)]) (m := heap)
      (heap := storeLE 1 heap (r 12) 0#64) (a := r 10) (by region) (by region)).trans value
    refine leads_branch (fun few => ?_) fun few => ?_
    · exact limits _ _ code (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        word (by omega) sign (by region) same
    · rv_run code' 130
      refine finish _ _ code (by constructor <;> rv_fact) (by rv_fact) ?_ sign (by region) same
      rw [overflow_flag word, ite_eq_left (by omega)]
      rv_fact
  · have sign : readLE (storeLE 1 heap (r 12) 1#64) (r 12) 1 = flag (compactNegative bits) := by
      rw [negative_flag word, ite_eq_left (by omega)]
      simp only [readMemory]
      rfl
    rv_run code'
    rw [ite_eq_right overLive]
    have code' := code .setCompact
    rv_run code'
    rw [toNat_small (show compactSize bits < 2 ^ 64 by omega)]
    have same := (number_changes (n := 32) (rs := [(r 12, 1)]) (m := heap)
      (heap := storeLE 1 heap (r 12) 1#64) (a := r 10) (by region) (by region)).trans value
    refine leads_branch (fun few => ?_) fun few => ?_
    · rv_run code' 130
      refine finish _ _ code (by constructor <;> rv_fact) (by rv_fact) ?_ sign (by region) same
      rw [overflow_flag word, ite_eq_left (by omega)]
      rv_fact
    · exact limits _ _ code (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        word (by omega) sign (by region) same

end

/-- With pointers to both flags SetCompact writes the number and the flags of the rule. -/
theorem leads_setCompact (host : Host p lib cell m) (code : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4352#64, 4352))
    (num : Owned p.readable p.writable 4 (r 10, 32))
    (neg : Owned p.readable p.writable 1 (r 12, 1))
    (over : Owned p.readable p.writable 1 (r 13, 1))
    (gaps : [(r 2 - 4352#64, 4352), (r 10, 32), (r 12, 1), (r 13, 1)].Pairwise Apart)
    (negLive : r 12 ≠ 0#64) (overLive : r 13 ≠ 0#64) (arg : (r 11).setWidth 32 = bits.toBitVec) :
    Leads p lib ⟨coreRV64SetCompactBase, r, m⟩
      (Returned ⟨coreRV64SetCompactBase, r, m⟩
        [(r 10, 32), (r 12, 1), (r 13, 1), (r 2 - 4352#64, 4352)] fun q heap =>
          q 10 = r 10 ∧ number heap (r 10) 32 = setCompact bits ∧
            readLE heap (r 12) 1 = flag (compactNegative bits) ∧
              readLE heap (r 13) 1 = flag (compactOverflow bits)) :=
  have rest := fun {a u heap} code d => flags (a := a) (p := p) (lib := lib) (cell := cell)
    (m := m) (r := r) (bits := bits) (u := u) (heap := heap)
    host link stack num neg over gaps code d
  decode host stack num (List.rel_of_pairwise_cons gaps (by simp)) code arg
    (fun _ _ code d => rest code d (.inl rfl) negLive overLive arg)
    fun _ _ code d => rest code d (.inr rfl) negLive overLive arg

set_option maxRecDepth 65536 in
/-- With two null pointers SetCompact writes the number of the rule. -/
theorem leads_setCompact_plain (host : Host p lib cell m) (code : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4352#64, 4352))
    (num : Owned p.readable p.writable 4 (r 10, 32))
    (gap : Apart (r 2 - 4352#64, 4352) (r 10, 32))
    (negNull : r 12 = 0#64) (overNull : r 13 = 0#64) (arg : (r 11).setWidth 32 = bits.toBitVec) :
    Leads p lib ⟨coreRV64SetCompactBase, r, m⟩
      (Returned ⟨coreRV64SetCompactBase, r, m⟩ [(r 10, 32), (r 2 - 4352#64, 4352)] fun q heap =>
        q 10 = r 10 ∧ number heap (r 10) 32 = setCompact bits) := by
  have leave := fun u heap => @leave p lib cell m heap r u
    [(r 10, 32), (r 2 - 4352#64, 4352)] (fun heap => number heap (r 10) 32 = setCompact bits)
    host link stack
  refine decode host stack num gap code arg (fun u heap code d => ?_) fun u heap code d => ?_
  all_goals
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
    obtain ⟨⟨u2, u20, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩, u8, u9, u18, u19,
      u21, changes, value⟩ := d
    have code' := code .setCompact
    rv_run code'
    rv_run code' 134
    exact leave _ _ code (by constructor <;> rv_fact) (by rv_fact) (by region) value

end BtcLean.Impl.ISA.RV64.Chain
