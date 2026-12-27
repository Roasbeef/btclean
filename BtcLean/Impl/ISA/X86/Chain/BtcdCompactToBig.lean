import BtcLean.Impl.ISA.BlockImages.BtcdWorkAMD64
import BtcLean.Impl.ISA.RV64.Chain.CompactValue
import BtcLean.Impl.ISA.RV64.Chain.CompactWord
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.X86.Chain.Go.BigLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # From a compact target to a big integer in btcd on x86-64

  CompactToBig makes a big integer from the mantissa and shifts it. For an
  exponent of at most three it shifts the mantissa before that, and otherwise it
  shifts the big integer. In the end it sets the sign.

  The proof has one part for each piece of code where several paths meet: the
  sign, the shift to the left and the allocation after the shift to the right.

  Checked claims:
  * `leads_compactToBig`: the result is a new integer with the value
    `compactBig` of the encoding.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Go (Given Constant Now Big Limbs)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow (compactSize compactWord)
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {a d c w : Word}
  {f g : Flags} {fs : Word} {len cap k cost v e : Nat} {z : Int}

/-- The code tests the sign bit with BT. -/
private theorem sign_bit (w : Word) :
    (BitVec.setWidth 32 w).getLsbD 23 = false ↔ w &&& 8388608#64 = 0#64 := by
  rw [show 8388608#64 = BitVec.twoPow 64 23 from rfl, BitVec.and_twoPow,
    BitVec.getLsbD_setWidth]
  cases w.getLsbD 23 <;> decide

set_option maxRecDepth 65536 in
/-- The code that sets the sign. -/
private theorem leads_sign
    (code : Linked G.p BtcdWorkAMD64.image heap)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 128) (3 * G.fee))
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 8)], 3 * G.fee, m⟩
      (r 4 + 18446744073709551488#64) G.deep
      [(a, 32), (r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8)]
      [(d, 8 * cap), (a, 32), (r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8), (r 4, 8)]
      [(a, 32), (d, 8 * cap)] k heap)
    (mid : Midway G 120 r m q heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (obj : Owned (reads G.p) (writes G.p) 8 (a, 32))
    (words : Owned (reads G.p) (writes G.p) 8 (d, 8 * cap))
    (one : Apart (a, 32) (d, 8 * cap))
    (value : Big heap a d len cap z) (small : cap ≤ 64) (sign : 0 ≤ z)
    (at_ : q 0 = a) (kept : readLE heap (r 4 + 8#64) 4 = w) :
    Leads G.p G.lib ⟨0x7a0953#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CompactToBigBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] (3 * G.fee)
        fun q heap =>
        NewBig G m heap (q 0) (if w &&& 8388608#64 = 0#64 then z else -z)) := by
  have len_ := value.size
  have sgn := value.sign
  have few : len < 2 ^ 32 := lt_of_le_of_lt value.limbs.fit value.limbs.small
  rw [ite_eq_right (by omega)] at sgn
  xgo_resume 120
  xgo_run
  refine leads_branch (fun plus => ?_) fun minus => ?_
  · xgo_run
    xgo_return
    rw [ite_eq_left ((sign_bit w).mp plus)]
    exact ⟨d, len, cap, made _ (.head _), made _ (.tail _ (.head _)), obj, words, one, value,
      small⟩
  · rw [ite_eq_right (minus ∘ (sign_bit w).mpr)]
    xgo_run
    refine leads_branch (fun zero => ?_) fun some => ?_
    · have zero : z = 0 := value.zero_iff.mp (by
        have := congrArg BitVec.toNat zero
        rw [BitVec.toNat_ofNat] at this
        simp only [BitVec.toNat_ofNat] at this
        omega)
      xgo_run
      xgo_return
      refine ⟨d, len, cap, made _ (.head _), made _ (.tail _ (.head _)), obj, words, one,
        value.neg ?_ (by region) (by region), small⟩
      rw [ite_eq_right (by omega)]
      simp only [readMemory]
      rfl
    · have some : z ≠ 0 := fun zero => some (by rw [value.zero_iff.mpr zero])
      xgo_run
      xgo_return
      refine ⟨d, len, cap, made _ (.head _), made _ (.tail _ (.head _)), obj, words, one,
        value.neg ?_ (by region) (by region), small⟩
      rw [ite_eq_left (by omega)]
      simp only [readMemory]
      rfl

private theorem narrow {v : Nat} (low : v < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 v)) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem wide {v : Nat} (low : v < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem again (y : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 y) = y := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

/-- The exponent. -/
private theorem size_bits (x : Word) :
    BitVec.setWidth 32 x >>> 24 = BitVec.ofNat 32 (compactSize (bitsOf x)) := by
  have : (bitsOf x).toNat < 2 ^ 32 := (bitsOf x).toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, compactSize,
    Nat.mod_eq_of_lt (by omega)]
  rfl

/-- The mantissa. -/
private theorem word_bits (x : Word) :
    BitVec.setWidth 32 x &&& 8388607#32 = BitVec.ofNat 32 ((bitsOf x).toNat % 2 ^ 23) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat ((bitsOf x).toNat % 2 ^ 23),
    Nat.mod_eq_of_lt (a := _ % 2 ^ 23) (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod _ 23

/-- The mantissa that is shifted right for a small exponent. -/
private theorem word_shift {bits : UInt32} (small : compactSize bits ≤ 3) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (bits.toNat % 2 ^ 23) >>>
      (((-(BitVec.ofNat 64 (compactSize bits) + 18446744073709551613#64)) <<< 3).toNat % 32)) =
      BitVec.ofNat 64 (compactWord bits) := by
  have amount : ((-(BitVec.ofNat 64 (compactSize bits) + 18446744073709551613#64)) <<< 3).toNat %
      32 = 8 * (3 - compactSize bits) := by
    generalize compactSize bits = e at small ⊢
    interval_cases e <;> decide
  rw [amount, compactWord, ite_eq_left small]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, show 2 ^ (8 * (3 - compactSize bits)) = 256 ^ (3 - compactSize bits)
      from pow_mul 2 8 _]
  rw [Nat.mod_eq_of_lt (a := _ % 2 ^ 23) (by omega)]

/-- The sign of the mantissa is plus. -/
private theorem plus {v : Nat} (small : v < 2 ^ 23) : ¬(BitVec.ofNat 64 v).toInt < 0 := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
  omega

private theorem shift_amount {e : Nat} (low : e < 256) :
    ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (e + 3))) +
      18446744073709551613#64) <<< 3).toNat = 8 * e := by
  rw [narrow (by omega)]
  have eq : BitVec.ofNat 64 (e + 3) + 18446744073709551613#64 = BitVec.ofNat 64 e := by
    rw [show (18446744073709551613#64) = -(3#64) from rfl, BitVec.ofNat_add, BitVec.add_assoc,
      BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.add_zero]
  rw [eq, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The code that allocates the integer and shifts it to the left. -/
private theorem leads_shift (rt : Runtime G) (big : BigLibrary G)
    (code : Linked G.p BtcdWorkAMD64.image heap)
    (type : Constant S btcdAMD64BigIntTypeBase btcdAMD64BigIntType)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 128) (3 * G.fee))
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 8)], 3 * G.fee, m⟩
      (r 4 + 18446744073709551488#64) G.deep
      [(d, 8 * len), (r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8)]
      [(d, 8 * len), (r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8), (r 4, 8)]
      [(d, 8 * len)] (2 * G.fee) heap)
    (mid : Midway G 120 r m q heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (words : Owned (reads G.p) (writes G.p) 8 (d, 8 * len))
    (limbs : Limbs heap d len len v) (few : len ≤ 1)
    (mant : readLE heap (r 4 + 18446744073709551560#64) 8 = BitVec.ofNat 64 v) (small : v < 2 ^ 23)
    (expo : readLE heap (r 4 + 18446744073709551556#64) 4 = BitVec.ofNat 64 (e + 3))
    (low : e < 256)
    (at_ : q 6 = d) (at' : q 3 = BitVec.ofNat 64 len) (kept : readLE heap (r 4 + 8#64) 4 = c) :
    Leads G.p G.lib ⟨0x7a08ae#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CompactToBigBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] (3 * G.fee)
        fun q heap =>
        NewBig G m heap (q 0)
          (if c &&& 8388608#64 = 0#64 then ((v * 256 ^ e : Nat) : Int)
            else -(v * 256 ^ e : Nat))) := by
  have flag := rt.flag
  have own : Within S.I (0xa32580#64, 48) := type.own
  have size : readLE S.start 0xa32580#64 8 = 32#64 := type.read 0 8 32 (by decide)
  have plus := plus small
  xgo_resume 120
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with u heap ⟨fresh, obj, zeros⟩
  xgo_run
  xgo_meet 0x7a08fa [0, 7 ↦ d, 8] with q heap
  xgo_run
  have shift := shift_amount low
  refine leads_have (fun heap => Limbs heap d len len v) (limbs.same (by region)) fun limbs => ?_
  xgo_call big.lsh _ _ _ _ _ len len v with q heap ⟨len', cap', less, size, room, more, slice,
    limbs⟩
  xgo_run
  xgo_meet 0x7a094c [0, 2] with w heap
  xgo_run 403
  rw [shift] at less
  rw [shift, show 2 ^ (8 * e) = 256 ^ e from pow_mul 2 8 e] at limbs
  refine leads_sign (S := S) (k := 0) (a := u 0) (d := q 0) (len := len') (cap := cap')
    (z := (v * 256 ^ e : Nat)) code ready ?_ ?_ spill obj slice (by region) ?_ (by omega)
    (Int.natCast_nonneg _) ?_ ?_
  · go_state
  · xgo_midway
  · constructor
    all_goals try simp only [readMemory]
    · rw [ite_eq_right (by omega)]
      rfl
    · rw [Int.natAbs_natCast]
      exact limbs.same (by region)
  all_goals simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- The code that allocates the integer for a small exponent. -/
private theorem leads_small (rt : Runtime G)
    (code : Linked G.p BtcdWorkAMD64.image heap)
    (type : Constant S btcdAMD64BigIntTypeBase btcdAMD64BigIntType)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 128) (3 * G.fee))
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 8)], 3 * G.fee, m⟩
      (r 4 + 18446744073709551488#64) G.deep
      [(d, 8 * len), (r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8)]
      [(d, 8 * len), (r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8), (r 4, 8)]
      [(d, 8 * len)] (2 * G.fee) heap)
    (mid : Midway G 120 r m q heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (words : Owned (reads G.p) (writes G.p) 8 (d, 8 * len))
    (limbs : Limbs heap d len len v) (few : len ≤ 1)
    (mant : readLE heap (r 4 + 18446744073709551552#64) 4 = BitVec.ofNat 64 v) (small : v < 2 ^ 23)
    (at_ : q 3 = d) (at' : q 1 = BitVec.ofNat 64 len) (kept : readLE heap (r 4 + 8#64) 4 = c) :
    Leads G.p G.lib ⟨0x7a0826#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CompactToBigBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] (3 * G.fee)
        fun q heap =>
        NewBig G m heap (q 0) (if c &&& 8388608#64 = 0#64 then (v : Int) else -(v : Int))) := by
  have flag := rt.flag
  have own : Within S.I (0xa32580#64, 48) := type.own
  have size : readLE S.start 0xa32580#64 8 = 32#64 := type.read 0 8 32 (by decide)
  have plus := plus small
  rw [← narrow (lt_trans small (by decide))] at plus
  xgo_resume 120
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with u heap ⟨fresh, obj, zeros⟩
  xgo_run
  xgo_meet 0x7a0870 [0, 1 ↦ d] with q heap
  xgo_run 403
  refine leads_sign (S := S) (k := 0) (a := u 0) (d := d) (len := len) (cap := len) (z := v)
    code ready ?_ ?_ spill obj words (by region) ?_ (by omega) (Int.natCast_nonneg _) ?_ ?_
  · go_state
  · xgo_midway
  · constructor
    all_goals try simp only [readMemory]
    · rw [ite_eq_right (by omega)]
      rfl
    · rw [Int.natAbs_natCast]
      exact limbs.same (by region)
  all_goals simp only [readKnown, readMemory]


set_option maxRecDepth 65536 in
/-- CompactToBig decodes the low half of RAX. -/
theorem leads_compactToBig (rt : Runtime G) (big : BigLibrary G)
    (code : Linked G.p BtcdWorkAMD64.image m)
    (type : Constant S btcdAMD64BigIntTypeBase btcdAMD64BigIntType)
    (word : Constant S btcdAMD64WordTypeBase btcdAMD64WordType)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 128) (3 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8)) :
    Leads G.p G.lib ⟨btcdAMD64CompactToBigBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CompactToBigBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] (3 * G.fee)
        fun q heap => NewBig G m heap (q 0) (compactBig (bitsOf (r 0)))) := by
  have flag := rt.flag
  have own : Within S.I (0x9d2400#64, 48) := word.own
  have size : readLE S.start 0x9d2400#64 8 = 8#64 := word.read 0 8 8 (by decide)
  xgo_start 120
  xgo_run
  have bound : compactSize (bitsOf (r 0)) < 256 :=
    Nat.div_lt_of_lt_mul (bitsOf (r 0)).toNat_lt
  rw [size_bits, wide (by omega)]
  refine leads_branch (fun large => ?_) fun small => ?_
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at large
    obtain ⟨e, eq⟩ : ∃ e, compactSize (bitsOf (r 0)) = e + 3 :=
      ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
    have value : compactWide (bitsOf (r 0)) = (bitsOf (r 0)).toNat % 2 ^ 23 * 256 ^ e := by
      rw [compactWide, compactWord, ite_eq_right (by omega), eq,
        ite_eq_right (by omega), Nat.add_sub_cancel]
    have low : (bitsOf (r 0)).toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
    rw [eq]
    have goal : compactBig (bitsOf (r 0)) =
        if BitVec.setWidth 64 (BitVec.setWidth 32 (r 0)) &&& 8388608#64 = 0#64 then
          (((bitsOf (r 0)).toNat % 2 ^ 23 * 256 ^ e : Nat) : Int)
        else -(((bitsOf (r 0)).toNat % 2 ^ 23 * 256 ^ e : Nat) : Int) := by
      rw [compactBig, value]
      simp only [bit_eq, ite_not]
    rw [goal]
    clear goal value large
    xgo_run
    rw [word_bits, wide (by omega)] at code ⊢
    generalize (bitsOf (r 0)).toNat % 2 ^ 23 = v at *
    refine leads_branch (fun zero => ?_) fun some => ?_
    · have zero : v = 0 := by
        have := congrArg BitVec.toNat zero
        simp only [BitVec.toNat_ofNat] at this
        omega
      subst zero
      xgo_run 238
      refine leads_shift (S := S) (d := 0#64) (len := 0) rt big code type ready ?_ ?_ spill
        (owned_empty 8) (Limbs.nil _ _) (by decide) ?_ low ?_ (by omega) ?_ ?_ ?_
      · replace now := now.empty 0#64
        go_state
      · xgo_midway
      all_goals simp only [↓readPut, readMemory, BitVec.ushiftRight_zero, again]
      all_goals first | rfl | exact narrow (by omega)
    · xgo_run
      xgo_call rt.newObject _ _ _ _ _ 8 8 with q heap ⟨fresh, obj, zeros⟩
      xgo_run 238
      refine leads_shift (S := S) (d := q 0) (len := 1) rt big code type ready ?_ ?_ spill
        obj (Limbs.single ?_ ?_ (by omega)) (by decide) ?_ low ?_ (by omega) ?_ ?_ ?_
      · go_state
      · xgo_midway
      all_goals try simp only [↓readPut, readMemory, BitVec.ushiftRight_zero, again]
      all_goals try exact narrow (by omega)
      rintro rfl
      exact some rfl
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at small
    xgo_run
    rw [word_bits, word_shift (not_lt.mp small)] at code ⊢
    have value : compactWide (bitsOf (r 0)) = compactWord (bitsOf (r 0)) := by
      rw [compactWide, ite_eq_left (not_lt.mp small)]
    have low := word_lt (bitsOf (r 0))
    have goal : compactBig (bitsOf (r 0)) =
        if BitVec.setWidth 64 (BitVec.setWidth 32 (r 0)) &&& 8388608#64 = 0#64 then
          ((compactWord (bitsOf (r 0)) : Nat) : Int)
        else -((compactWord (bitsOf (r 0)) : Nat) : Int) := by
      rw [compactBig, value]
      simp only [bit_eq, ite_not]
    rw [goal]
    clear goal value
    generalize compactWord (bitsOf (r 0)) = v at *
    refine leads_branch (fun zero => ?_) fun some => ?_
    · have zero : v = 0 := by
        have := congrArg BitVec.toNat zero
        simp only [BitVec.toNat_ofNat] at this
        omega
      subst zero
      xgo_run 102
      refine leads_small (S := S) (d := 0#64) (len := 0) rt code type ready ?_ ?_ spill
        (owned_empty 8) (Limbs.nil _ _) (by decide) ?_ low ?_ ?_ ?_
      · replace now := now.empty 0#64
        go_state
      · xgo_midway
      all_goals simp only [↓readPut, readMemory, BitVec.ushiftRight_zero, again]
      all_goals rfl
    · xgo_run
      xgo_call rt.newObject _ _ _ _ _ 8 8 with q heap ⟨fresh, obj, zeros⟩
      xgo_run 102
      refine leads_small (S := S) (d := q 0) (len := 1) rt code type ready ?_ ?_ spill
        obj (Limbs.single ?_ ?_ (by omega)) (by decide) ?_ low ?_ ?_ ?_
      · go_state
      · xgo_midway
      all_goals try simp only [↓readPut, readMemory, BitVec.ushiftRight_zero, again]
      all_goals try exact narrow (by omega)
      rintro rfl
      exact some rfl

end BtcLean.Impl.ISA.X86.Chain
