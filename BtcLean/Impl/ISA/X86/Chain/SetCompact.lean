import BtcLean.Consensus.Pow.Compact
import BtcLean.Impl.ISA.X86.Chain.UintShl

/-!
  # Decoding a compact target in Core on x86-64

  SetCompact splits the 32 bits into a size and a word. It writes the shifted
  word and, if the caller passes pointers, the two flags.

  Checked claims:
  * `leads_setCompact`: with pointers to both flags the function writes the
    number, the negative flag and the overflow flag of the rule.
  * `leads_setCompact_plain`: with two null pointers it writes the number.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow (setCompact compactNegative compactOverflow compactSize compactWord)
open Wide

variable {p : Permissions} {lib : Library} {fs a : Word} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags} {rs : List (Word × Nat)} {Q : Memory → Prop} {bits : UInt32} {k n : Nat}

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

private theorem zero_small (small : k < 2 ^ 32) : BitVec.ofNat 32 k = 0#32 ↔ k = 0 := by
  rw [← BitVec.toNat_inj, toNat_small32 small]
  rfl

private theorem size_bits (bits : UInt32) :
    bits.toBitVec >>> 24 = BitVec.ofNat 32 (compactSize bits) := by
  have := size_lt bits
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_small32 (by omega), compactSize,
    UInt32.toNat_toBitVec]

private theorem word_bits (bits : UInt32) :
    bits.toBitVec &&& 8388607#32 = BitVec.ofNat 32 (bits.toNat % 2 ^ 23) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_small32 (by omega), BitVec.toNat_and, UInt32.toNat_toBitVec]
  exact Nat.and_two_pow_sub_one_eq_mod _ 23

private theorem up (low : 3 < k) (high : k < 256) :
    ((BitVec.ofNat 64 k <<< 3 + 18446744073709551592#64).setWidth 32).toNat = 8 * (k - 3) := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem down (low : k ≤ 3) :
    ((3#32 - BitVec.ofNat 32 k) <<< 3).toNat % 32 = 8 * (3 - k) := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

private theorem cut (small : n < 2 ^ 32) :
    BitVec.ofNat 32 n >>> k = BitVec.ofNat 32 (n / 2 ^ k) := by
  have le : n / 2 ^ k ≤ n := Nat.div_le_self _ _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_small32 small,
    toNat_small32 (by omega)]

private theorem large_value (large : 3 < compactSize bits) (first : k = compactWord bits)
    (count : n = 8 * (compactSize bits - 3)) : k * 2 ^ n % 2 ^ 256 = setCompact bits := by
  rw [first, count, setCompact, ite_eq_right (by omega), Nat.pow_mul]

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

/-- Read a word that the function copied in two halves. -/
local macro "halves" : tactic => `(tactic|
  simp only [readMemory, BitVec.ushiftRight_zero, BitVec.add_assoc, addLiterals, Nat.reduceDiv,
    BitVec.reduceSetWidth, load_first_32 (k := 8) (by decide) (by decide),
    load_part_32 (k := 8) (s := 32) (by decide) (by decide) (by decide)])

/-- The frame of the function after the prologue. -/
private structure Frame (fs : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  u3 : u 3 = r 7
  u4 : u 4 = r 4 - 136#64
  forward : Forward u
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  sg : readLE heap (r 4 - 64#64) 8 = readLE m (fs + 40#64) 8

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem leave (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 200#64, 200)) (top : Shown (reads p) 8 (r 4, 8))
    (code : Linked p CoreUintAMD64.image heap) (frame : Frame fs r m u heap)
    (guarded : readLE heap (fs + 40#64) 8 = readLE m (fs + 40#64) 8)
    (linked : readLE heap (r 4) 8 = readLE m (r 4) 8) (changes : Changes rs m heap) (ok : Q heap) :
    Leads p lib ⟨coreAMD64SetCompactBase + 309#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64SetCompactBase, r, f, m, fs⟩ rs
        fun q heap => q 0 = r 7 ∧ Q heap) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u3, u4, forward, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have code' := code .setCompact
  x_run code'
  x_run code'
  x_return
  exact ⟨trivial, ok⟩

/-- The state after the number was written. -/
private structure Decoded (fs : Word) (r : Nat → Word) (m : Memory) (bits : UInt32)
    (u : Nat → Word) (heap : Memory) : Prop where
  frame : Frame fs r m u heap
  u5 : u 5 = bits.toBitVec.setWidth 64
  u12 : u 12 = r 2
  u13 : u 13 = BitVec.ofNat 64 (compactWord bits)
  u14 : u 14 = BitVec.ofNat 64 (compactSize bits)
  u15 : u 15 = r 1
  changes : Changes [(r 7, 32), (r 4 - 200#64, 200)] m heap
  value : number heap (r 7) 32 = setCompact bits

set_option maxRecDepth 65536 in
/-- The part before the flags. -/
private theorem decode {post : State → Prop} (host : Host p lib fs) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 200#64, 200))
    (num : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 200#64, 200) (r 7, 32))
    (code : Linked p CoreUintAMD64.image m) (arg : (r 6).setWidth 32 = bits.toBitVec)
    (small : ∀ u g heap, Linked p CoreUintAMD64.image heap → Decoded fs r m bits u heap →
      u 2 = r 2 →
      Leads p lib ⟨coreAMD64SetCompactBase + 145#64, u, g, heap, fs⟩ post)
    (large : ∀ u g heap, Linked p CoreUintAMD64.image heap → Decoded fs r m bits u heap →
      Leads p lib ⟨coreAMD64SetCompactBase + 280#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64SetCompactBase, r, f, m, fs⟩ post := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .setCompact
  have size := size_lt bits
  have less : bits.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  x_run code'
  simp only [arg, size_bits, word_bits, wide_small (show compactSize bits < 2 ^ 32 by omega),
    wide_small (show bits.toNat % 2 ^ 23 < 2 ^ 32 by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have h : 3 < compactSize bits := by
      rw [compactSize]
      rw [UInt32.toNat_toBitVec] at h
      omega
    have word : compactWord bits = bits.toNat % 2 ^ 23 := by
      rw [compactWord, ite_eq_right (by omega)]
    x_run code'
    x_call leads_uintShl host code with q heap changes ⟨result, shifted⟩
    refine large _ _ _ code ⟨by constructor <;> x_fact, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try x_fact
    · rw [word]
    · refine shifted.trans (large_value h ?_ (by rw [narrow_wide, up h size]))
      rw [word]
      have few : bits.toNat % 2 ^ 23 < 2 ^ 32 := by omega
      refine lone ?_ few ?_ ?_ ?_ ?_ <;> halves
      simp only [narrow_ofNat, wide_small few]
  · have h : compactSize bits ≤ 3 := by
      rw [compactSize]
      rw [UInt32.toNat_toBitVec] at h
      omega
    have word : compactWord bits = bits.toNat % 2 ^ 23 / 2 ^ (8 * (3 - compactSize bits)) := by
      rw [compactWord, ite_eq_left (by omega), Nat.pow_mul]
    have few : compactWord bits < 2 ^ 32 := lt_trans (word_lt bits) (by decide)
    x_run code' 145
    simp only [narrow_ofNat, down h, cut (show bits.toNat % 2 ^ 23 < 2 ^ 32 by omega), ← word,
      wide_small few] at code ⊢
    refine small _ _ _ code ⟨by constructor <;> x_fact, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      (by x_fact)
    all_goals try x_fact
    rw [setCompact, ite_eq_left (by omega)]
    refine lone ?_ few ?_ ?_ ?_ ?_ <;> halves
    rw [narrow_ofNat, wide_small few]

/-- A flag as the compiler stores it. -/
def flag (b : Bool) : Word := if b then 1#64 else 0#64

private theorem flag_byte (b : Bool) : ((flag b).setWidth 8).setWidth 64 = flag b := by
  cases b <;> rfl

private theorem overflow_flag (word : compactWord bits ≠ 0) : flag (compactOverflow bits) =
    if 34 < compactSize bits ∨ 255 < compactWord bits ∧ 33 < compactSize bits ∨
      65535 < compactWord bits ∧ 32 < compactSize bits then 1#64 else 0#64 := by
  simp [flag, compactOverflow, word, or_assoc]

private theorem sign_bit (bits : UInt32) :
    bits.toBitVec &&& 8388608#32 = 0#32 ↔ bits.toNat / 2 ^ 23 % 2 = 0 := by
  rw [show 8388608#32 = BitVec.twoPow 32 23 from rfl, BitVec.and_twoPow, BitVec.getLsbD,
    UInt32.toNat_toBitVec, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (bits.toNat / 2 ^ 23) with h | h <;>
    rw [h] <;> decide

private theorem negative_flag (word : compactWord bits ≠ 0) : flag (compactNegative bits) =
    if bits.toNat / 2 ^ 23 % 2 = 1 then 1#64 else 0#64 := by
  simp [flag, compactNegative, word]

private theorem both {x y : Word} {P S : Prop} [Decidable P] [Decidable S] :
    (((blend 8 x (if P then 1#8 else 0#8)).setWidth 32 &&&
      (blend 8 y (if S then 1#8 else 0#8)).setWidth 32).setWidth 64).setWidth 8 =
        (if P ∧ S then 1#64 else 0#64).setWidth 8 := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_and,
    BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
    blend_read_8, blend_read_8]
  by_cases hP : P <;> by_cases hS : S <;> simp [hP, hS]

/-- The number and both flags. -/
private def Flagged (r : Nat → Word) (bits : UInt32) (heap : Memory) : Prop :=
  number heap (r 7) 32 = setCompact bits ∧ readLE heap (r 2) 1 = flag (compactNegative bits) ∧
    readLE heap (r 1) 1 = flag (compactOverflow bits)

/-- The ranges that the function writes. -/
private abbrev touched (r : Nat → Word) : List (Word × Nat) :=
  [(r 7, 32), (r 2, 1), (r 1, 1), (r 4 - 200#64, 200)]

section
variable (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
  (stack : Owned (reads p) (writes p) 16 (r 4 - 200#64, 200)) (top : Shown (reads p) 8 (r 4, 8))
  (num : Owned (reads p) (writes p) 4 (r 7, 32)) (neg : Owned (reads p) (writes p) 1 (r 2, 1))
  (over : Owned (reads p) (writes p) 1 (r 1, 1))
  (gaps : [(r 4 - 200#64, 200), (r 7, 32), (r 2, 1), (r 1, 1), (r 4, 8)].Pairwise Apart)
  (code : Linked p CoreUintAMD64.image heap)

include host link stack top num neg over gaps code

set_option maxRecDepth 65536 in
/-- The store of the overflow flag. -/
private theorem finish (frame : Frame fs r m u heap) (u15 : u 15 = r 1)
    (u0 : (u 0).setWidth 8 = (flag (compactOverflow bits)).setWidth 8)
    (sign : readLE heap (r 2) 1 = flag (compactNegative bits))
    (changes : Changes (touched r) m heap) (value : number heap (r 7) 32 = setCompact bits) :
    Leads p lib ⟨coreAMD64SetCompactBase + 306#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64SetCompactBase, r, f, m, fs⟩ (touched r) fun q heap =>
        q 0 = r 7 ∧ Flagged r bits heap) := by
  have leave := fun u g heap => @leave p lib fs m heap r u f g (touched r) (Flagged r bits)
    host link stack top
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u3, u4, forward, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have code' := code .setCompact
  x_run code' 309
  refine leave _ _ _ code (by constructor <;> x_fact) (by x_fact) (by x_fact) (by region)
    ⟨?_, ?_, ?_⟩
  · exact (number_changes (rs := [(r 1, 1)]) (by region) (by region)).trans value
  · simp only [readMemory]
  · simp only [readMemory, BitVec.ushiftRight_zero]
    rw [u0, flag_byte, flag_byte]

set_option maxRecDepth 65536 in
/-- The size of a nonzero word decides about the overflow. -/
private theorem limits (frame : Frame fs r m u heap) (u15 : u 15 = r 1)
    (u13 : u 13 = BitVec.ofNat 64 (compactWord bits))
    (u14 : u 14 = BitVec.ofNat 64 (compactSize bits))
    (word : compactWord bits ≠ 0) (few : compactSize bits ≤ 34)
    (sign : readLE heap (r 2) 1 = flag (compactNegative bits))
    (changes : Changes (touched r) m heap) (value : number heap (r 7) 32 = setCompact bits) :
    Leads p lib ⟨coreAMD64SetCompactBase + 388#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64SetCompactBase, r, f, m, fs⟩ (touched r) fun q heap =>
        q 0 = r 7 ∧ Flagged r bits heap) := by
  have finish := fun u g => @finish p lib fs m heap r u f g bits host link stack top num neg over
    gaps code
  have small := word_lt bits
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u3, u4, forward, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have code' := code .setCompact
  x_run code' 407
  rw [narrow_ofNat, toNat_small32 (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · x_run code' 306
    refine finish _ _ (by constructor <;> x_fact) (by x_fact) ?_ sign changes value
    simp only [↓readPut, both, narrow_ofNat]
    rw [toNat_small32 (by omega), toInt_small32 (by omega), overflow_flag word]
    exact congrArg _ (if_congr (by omega) rfl rfl)
  · x_run code' 407 306
    rw [narrow_ofNat, toInt_small32 (by omega)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · x_run code' 306
      refine finish _ _ (by constructor <;> x_fact) (by x_fact) ?_ sign changes value
      rw [overflow_flag word, ite_eq_left (by omega)]
      rfl
    · x_run code' 306
      refine finish _ _ (by constructor <;> x_fact) (by x_fact) ?_ sign changes value
      simp only [↓readPut, both, narrow_ofNat]
      rw [toNat_small32 (by omega), toInt_small32 (by omega), overflow_flag word]
      exact congrArg _ (if_congr (by omega) rfl rfl)

set_option maxRecDepth 65536 in
/-- The code after the number: both flags. -/
private theorem flags (d : Decoded fs r m bits u heap)
    (overLive : r 1 ≠ 0#64) :
    Leads p lib ⟨coreAMD64SetCompactBase + 154#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64SetCompactBase, r, f, m, fs⟩ (touched r) fun q heap =>
        q 0 = r 7 ∧ Flagged r bits heap) := by
  have finish := fun u g heap => @finish p lib fs m heap r u f g bits host link stack top num neg
    over gaps
  have limits := fun u g heap => @limits p lib fs m heap r u f g bits host link stack top num neg
    over gaps
  have size := size_lt bits
  have small := word_lt bits
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨⟨u3, u4, forward, s15, s14, s13, s12, s5, s3, sg⟩, u5, u12, u13, u14, u15, changes,
    value⟩ := d
  have code' := code .setCompact
  x_run code'
  simp only [narrow_ofNat, zero_small (show compactWord bits < 2 ^ 32 by omega)]
  refine leads_branch (fun word => ?_) fun word => ?_
  · x_run code'
    rw [ite_eq_right overLive]
    x_run code' 306
    refine finish _ _ _ code (by constructor <;> x_fact) (by x_fact) ?_ ?_ (by region)
      ((number_changes (rs := [(r 2, 1)]) (by region) (by region)).trans value)
    · rw [show compactOverflow bits = false by simp [compactOverflow, word]]
      rfl
    · rw [show compactNegative bits = false by simp [compactNegative, word]]
      simp only [readMemory]
      rfl
  x_run code'
  simp only [sign_bit]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have sign : readLE (storeLE 1 heap (r 2) 0#64) (r 2) 1 = flag (compactNegative bits) := by
      rw [negative_flag word, ite_eq_right (by omega)]
      simp only [readMemory]
      rfl
    have same := (number_changes (n := 32) (rs := [(r 2, 1)]) (m := heap)
      (heap := storeLE 1 heap (r 2) 0#64) (a := r 7) (by region) (by region)).trans value
    x_run code'
    rw [ite_eq_right overLive]
    x_run code'
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun few => ?_) fun few => ?_
    · exact limits _ _ _ code (by constructor <;> x_fact) (by x_fact) (by x_fact) (by x_fact)
        word few sign (by region) same
    · x_run code' 306
      refine finish _ _ _ code (by constructor <;> x_fact) (by x_fact) ?_ sign (by region) same
      rw [overflow_flag word, ite_eq_left (by omega)]
      rfl
  · have sign : readLE (storeLE 1 heap (r 2) 1#64) (r 2) 1 = flag (compactNegative bits) := by
      rw [negative_flag word, ite_eq_left (by omega)]
      simp only [readMemory]
      rfl
    have same := (number_changes (n := 32) (rs := [(r 2, 1)]) (m := heap)
      (heap := storeLE 1 heap (r 2) 1#64) (a := r 7) (by region) (by region)).trans value
    x_run code'
    rw [ite_eq_right overLive]
    x_run code' 388
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun few => ?_) fun few => ?_
    · x_run code' 306
      refine finish _ _ _ code (by constructor <;> x_fact) (by x_fact) ?_ sign (by region) same
      rw [overflow_flag word, ite_eq_left (by omega)]
      rfl
    · exact limits _ _ _ code (by constructor <;> x_fact) (by x_fact) (by x_fact) (by x_fact)
        word (by omega) sign (by region) same

end

/-- With pointers to both flags SetCompact writes the number and the flags of the rule. -/
theorem leads_setCompact (host : Host p lib fs) (code : Linked p CoreUintAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 200#64, 200)) (top : Shown (reads p) 8 (r 4, 8))
    (num : Owned (reads p) (writes p) 4 (r 7, 32)) (neg : Owned (reads p) (writes p) 1 (r 2, 1))
    (over : Owned (reads p) (writes p) 1 (r 1, 1))
    (gaps : [(r 4 - 200#64, 200), (r 7, 32), (r 2, 1), (r 1, 1), (r 4, 8)].Pairwise Apart)
    (negLive : r 2 ≠ 0#64) (overLive : r 1 ≠ 0#64) (arg : (r 6).setWidth 32 = bits.toBitVec) :
    Leads p lib ⟨coreAMD64SetCompactBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64SetCompactBase, r, f, m, fs⟩
        [(r 7, 32), (r 2, 1), (r 1, 1), (r 4 - 200#64, 200)] fun q heap =>
          q 0 = r 7 ∧ number heap (r 7) 32 = setCompact bits ∧
            readLE heap (r 2) 1 = flag (compactNegative bits) ∧
              readLE heap (r 1) 1 = flag (compactOverflow bits)) := by
  have rest := fun u g heap code d => @flags p lib fs m heap r u f g bits host link stack top num
    neg over gaps code d overLive
  refine decode host df stack num (List.rel_of_pairwise_cons gaps (by simp)) code arg
    (fun u g heap code d u2 => ?_) fun u g heap code d => ?_
  all_goals
    have code' := code .setCompact
    have d' := d
    obtain ⟨guard, guardFixed, keep, _, _⟩ := host
    obtain ⟨⟨u3, u4, forward, s15, s14, s13, s12, s5, s3, sg⟩, u5, u12, u13, u14, u15, changes,
      value⟩ := d
    x_run code' 154
    rw [ite_eq_right negLive]
    exact rest _ _ _ code d'

set_option maxRecDepth 65536 in
/-- With two null pointers SetCompact writes the number of the rule. -/
theorem leads_setCompact_plain (host : Host p lib fs) (code : Linked p CoreUintAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 200#64, 200)) (top : Shown (reads p) 8 (r 4, 8))
    (num : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 200#64, 200) (r 7, 32))
    (back : Apart (r 4, 8) (r 7, 32)) (negNull : r 2 = 0#64) (overNull : r 1 = 0#64)
    (arg : (r 6).setWidth 32 = bits.toBitVec) :
    Leads p lib ⟨coreAMD64SetCompactBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64SetCompactBase, r, f, m, fs⟩
        [(r 7, 32), (r 4 - 200#64, 200)] fun q heap =>
          q 0 = r 7 ∧ number heap (r 7) 32 = setCompact bits) := by
  have leave := fun u g heap => @leave p lib fs m heap r u f g [(r 7, 32), (r 4 - 200#64, 200)]
    (fun heap => number heap (r 7) 32 = setCompact bits) host link stack top
  refine decode host df stack num gap code arg (fun u g heap code d u2 => ?_)
    fun u g heap code d => ?_
  all_goals
    obtain ⟨guard, guardFixed, keep, _, _⟩ := host
    obtain ⟨⟨u3, u4, forward, s15, s14, s13, s12, s5, s3, sg⟩, u5, u12, u13, u14, u15, changes,
      value⟩ := d
    have code' := code .setCompact
    x_run code'
    x_run code' 309
    exact leave _ _ _ code (by constructor <;> x_fact) (by x_fact) (by x_fact) (by region) value

end BtcLean.Impl.ISA.X86.Chain
