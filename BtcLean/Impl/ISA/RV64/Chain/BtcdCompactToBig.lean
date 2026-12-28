import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkRV64
import BtcLean.Impl.ISA.RV64.Chain.CompactValue
import BtcLean.Impl.ISA.RV64.Chain.CompactWord
import BtcLean.Impl.ISA.RV64.Chain.Go.BigLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # From a compact target to a big integer in btcd on RV64

  CompactToBig makes a big integer from the mantissa and shifts it. For an
  exponent of at most three it shifts the mantissa before that, and otherwise it
  shifts the big integer. In the end it sets the sign.

  The proof has one part for each piece of code where several paths meet: the
  sign, the shift to the left and the allocation after the shift to the right.

  Checked claims:
  * `leads_compactToBig`: the result is a new integer with the value
    `compactBig` of the encoding.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow (compactSize compactWord)
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {a d c w : Word}
  {len cap k cost v e : Nat} {z : Int}

set_option maxRecDepth 65536 in
/-- The code that sets the sign. -/
private theorem leads_sign
    (code : Linked G.p BtcdWorkRV64.image heap)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 8)], cost, m⟩ (r 2 + 18446744073709551488#64) G.deep
      [(a, 32), (r 2 + 18446744073709551488#64, 128), (r 2 + 8#64, 8)]
      [(d, 8 * cap), (a, 32), (r 2 + 18446744073709551488#64, 128), (r 2 + 8#64, 8)]
      [(a, 32), (d, 8 * cap)] k heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551488#64, 128))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (obj : Owned G.p.readable G.p.writable 8 (a, 32))
    (words : Owned G.p.readable G.p.writable 8 (d, 8 * cap))
    (one : Apart (a, 32) (d, 8 * cap))
    (two : Apart (a, 32) (r 2 + 18446744073709551488#64, 128))
    (value : Big heap a d len cap z) (small : cap ≤ 64) (sign : 0 ≤ z)
    (link : (r 1).toNat % 2 = 0)
    (back : readLE heap (r 2 + 18446744073709551488#64) 8 = r 1)
    (top : q 2 = r 2 + 18446744073709551488#64) (thread : q 27 = r 27)
    (at_ : q 10 = a) (kept : readLE heap (r 2 + 8#64) 4 = w) :
    Leads G.p G.lib ⟨0x2db8aa#64, q, heap⟩
      (Returned G ⟨btcdRV64CompactToBigBase, r, m⟩ [(r 2 + 8#64, 8)] cost fun q heap =>
        NewBig G m heap (q 10) (if w &&& 8388608#64 = 0#64 then z else -z)) := by
  have len_ := value.size
  have sgn := value.sign
  have few : len < 2 ^ 32 := lt_of_le_of_lt value.limbs.fit value.limbs.small
  rw [ite_eq_right (by omega)] at sgn
  go_run
  refine leads_branch (fun plus => ?_) fun minus => ?_
  · go_run
    go_return
    rw [ite_eq_left plus]
    exact ⟨d, len, cap, made _ (.head _), made _ (.tail _ (.head _)), obj, words, one, value,
      small⟩
  · rw [ite_eq_right minus]
    go_run
    refine leads_branch (fun zero => ?_) fun some => ?_
    · have zero : z = 0 := value.zero_iff.mp (by
        have := congrArg BitVec.toNat zero
        rw [BitVec.toNat_ofNat] at this
        simp only [BitVec.toNat_ofNat] at this
        omega)
      go_run
      go_return
      refine ⟨d, len, cap, made _ (.head _), made _ (.tail _ (.head _)), obj, words, one,
        value.neg ?_ (by region) (by region), small⟩
      rw [ite_eq_right (by omega)]
      simp only [readMemory]
      rfl
    · have some : z ≠ 0 := fun zero => some (by rw [value.zero_iff.mpr zero])
      go_run
      go_return
      refine ⟨d, len, cap, made _ (.head _), made _ (.tail _ (.head _)), obj, words, one,
        value.neg ?_ (by region) (by region), small⟩
      rw [ite_eq_left (by omega)]
      simp only [readMemory]
      rfl


private theorem narrow {v : Nat} (low : v < 2 ^ 23) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 v)) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem shift_amount {e : Nat} (low : e < 256) :
    ((BitVec.ofNat 64 (e + 3) + 18446744073709551613#64) <<< 3).toNat = 8 * e := by
  have eq : BitVec.ofNat 64 (e + 3) + 18446744073709551613#64 = BitVec.ofNat 64 e := by
    rw [show (18446744073709551613#64) = -(3#64) from rfl, BitVec.ofNat_add, BitVec.add_assoc,
      BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.add_zero]
  rw [eq, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The code that allocates the integer and shifts it to the left. -/
private theorem leads_shift (rt : Runtime G) (big : BigLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdWorkRV64.image heap)
    (type : Constant S btcdRV64BigIntTypeBase btcdRV64BigIntType)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 8)], cost, m⟩ (r 2 + 18446744073709551488#64) G.deep
      [(d, 8 * len), (r 2 + 18446744073709551488#64, 128), (r 2 + 8#64, 8)]
      [(d, 8 * len), (r 2 + 18446744073709551488#64, 128), (r 2 + 8#64, 8)]
      [(d, 8 * len)] (2 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551488#64, 128))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (words : Owned G.p.readable G.p.writable 8 (d, 8 * len))
    (one : Apart (d, 8 * len) (r 2 + 18446744073709551488#64, 128))
    (two : Apart (d, 8 * len) (r 2 + 8#64, 8))
    (limbs : Limbs heap d len len v) (few : len ≤ 1)
    (link : (r 1).toNat % 2 = 0)
    (back : readLE heap (r 2 + 18446744073709551488#64) 8 = r 1)
    (mant : readLE heap (r 2 + 18446744073709551556#64) 4 = BitVec.ofNat 64 v) (small : v < 2 ^ 23)
    (expo : readLE heap (r 2 + 18446744073709551568#64) 8 = BitVec.ofNat 64 (e + 3))
    (low : e < 256)
    (top : q 2 = r 2 + 18446744073709551488#64) (thread : q 27 = G.thread)
    (thread' : r 27 = G.thread)
    (at_ : q 8 = d) (at' : q 7 = BitVec.ofNat 64 len) (kept : readLE heap (r 2 + 8#64) 4 = c) :
    Leads G.p G.lib ⟨0x2db828#64, q, heap⟩
      (Returned G ⟨btcdRV64CompactToBigBase, r, m⟩ [(r 2 + 8#64, 8)] cost fun q heap =>
        NewBig G m heap (q 10)
          (if c &&& 8388608#64 = 0#64 then ((v * 256 ^ e : Nat) : Int)
            else -(v * 256 ^ e : Nat))) := by
  have flag := rt.flag
  have own : Within S.I (0x51bf40#64, 48) := type.own
  have size : readLE S.start 0x51bf40#64 8 = 32#64 := type.read 0 8 32 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 32 8 with u heap ⟨fresh, obj, zeros⟩
  go_run
  have plus : ¬(BitVec.ofNat 64 v).toInt < 0 := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
    omega
  simp only [ite_eq_right plus] at jumps code ⊢
  go_meet 0x2db866 [10, 13 ↦ d, 15] with q heap
  go_run
  have shift := shift_amount low
  refine leads_have (fun heap => Limbs heap d len len v) (limbs.same (by region)) fun limbs => ?_
  go_call big.lsh _ _ _ len len v with q heap ⟨len', cap', less, size, room, more, slice,
    limbs⟩
  go_run
  go_meet 0x2db8a4 [5, 10] with w heap
  go_run 354
  rw [shift] at less
  rw [shift, show 2 ^ (8 * e) = 256 ^ e from pow_mul 2 8 e] at limbs
  refine leads_sign (S := S) (k := 0) (a := u 10) (d := q 10) (len := len') (cap := cap')
    (z := (v * 256 ^ e : Nat)) code ?_ frame spill obj slice (by region) (by region) ?_ (by omega)
    (Int.natCast_nonneg _) link ?_ ?_ ?_ ?_ ?_
  · go_state
  · constructor
    all_goals try simp only [readMemory]
    · rw [ite_eq_right (by omega)]
      rfl
    · rw [Int.natAbs_natCast]
      exact limbs.same (by region)
  all_goals simp only [↓readPut, readKnown, readMemory]

set_option maxRecDepth 65536 in
/-- The code that allocates the integer for a small exponent. -/
private theorem leads_small (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdWorkRV64.image heap)
    (type : Constant S btcdRV64BigIntTypeBase btcdRV64BigIntType)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 8)], cost, m⟩ (r 2 + 18446744073709551488#64) G.deep
      [(d, 8 * len), (r 2 + 18446744073709551488#64, 128), (r 2 + 8#64, 8)]
      [(d, 8 * len), (r 2 + 18446744073709551488#64, 128), (r 2 + 8#64, 8)]
      [(d, 8 * len)] (2 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551488#64, 128))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (words : Owned G.p.readable G.p.writable 8 (d, 8 * len))
    (one : Apart (d, 8 * len) (r 2 + 18446744073709551488#64, 128))
    (limbs : Limbs heap d len len v) (few : len ≤ 1)
    (link : (r 1).toNat % 2 = 0)
    (back : readLE heap (r 2 + 18446744073709551488#64) 8 = r 1)
    (mant : readLE heap (r 2 + 18446744073709551560#64) 8 = BitVec.ofNat 64 v) (small : v < 2 ^ 23)
    (top : q 2 = r 2 + 18446744073709551488#64) (thread : q 27 = G.thread)
    (thread' : r 27 = G.thread)
    (at_ : q 7 = d) (at' : q 6 = BitVec.ofNat 64 len) (kept : readLE heap (r 2 + 8#64) 4 = c) :
    Leads G.p G.lib ⟨0x2db7b8#64, q, heap⟩
      (Returned G ⟨btcdRV64CompactToBigBase, r, m⟩ [(r 2 + 8#64, 8)] cost fun q heap =>
        NewBig G m heap (q 10) (if c &&& 8388608#64 = 0#64 then (v : Int) else -(v : Int))) := by
  have flag := rt.flag
  have own : Within S.I (0x51bf40#64, 48) := type.own
  have size : readLE S.start 0x51bf40#64 8 = 32#64 := type.read 0 8 32 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 32 8 with u heap ⟨fresh, obj, zeros⟩
  go_run
  have plus : ¬(BitVec.ofNat 64 v).toInt < 0 := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
    omega
  simp only [ite_eq_right plus] at jumps code ⊢
  go_meet 0x2db7f8 [5 ↦ d, 10] with q heap
  go_run 354
  refine leads_sign (S := S) (k := 0) (a := u 10) (d := d) (len := len) (cap := len) (z := v)
    code ?_ frame spill obj words (by region) (by region) ?_ (by omega)
    (Int.natCast_nonneg _) link ?_ ?_ ?_ ?_ ?_
  · go_state
  · constructor
    all_goals try simp only [readMemory]
    · rw [ite_eq_right (by omega)]
      rfl
    · rw [Int.natAbs_natCast]
      exact limbs.same (by region)
  all_goals simp only [readKnown, readMemory]


set_option maxRecDepth 65536 in
/-- CompactToBig decodes the low half of A0. -/
theorem leads_compactToBig (rt : Runtime G) (big : BigLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdWorkRV64.image m)
    (type : Constant S btcdRV64BigIntTypeBase btcdRV64BigIntType)
    (word : Constant S btcdRV64WordTypeBase btcdRV64WordType)
    (ready : Ready G S r m [(r 2 + 8#64, 8)] [] (G.deep + 128) (3 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8)) :
    Leads G.p G.lib ⟨btcdRV64CompactToBigBase, r, m⟩
      (Returned G ⟨btcdRV64CompactToBigBase, r, m⟩ [(r 2 + 8#64, 8)] (3 * G.fee) fun q heap =>
        NewBig G m heap (q 10) (compactBig (bitsOf (r 10)))) := by
  have flag := rt.flag
  have own : Within S.I (0x4bb8e0#64, 48) := word.own
  have size : readLE S.start 0x4bb8e0#64 8 = 8#64 := word.read 0 8 8 (by decide)
  go_start 128
  go_run
  rw [mantissa_eq, exponent_eq]
  have bound : compactSize (bitsOf (r 10)) < 256 :=
    Nat.div_lt_of_lt_mul (bitsOf (r 10)).toNat_lt
  refine leads_branch (fun large => ?_) fun small => ?_
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at large
    obtain ⟨e, eq⟩ : ∃ e, compactSize (bitsOf (r 10)) = e + 3 :=
      ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
    have value : compactWide (bitsOf (r 10)) = (bitsOf (r 10)).toNat % 2 ^ 23 * 256 ^ e := by
      rw [compactWide, compactWord, ite_eq_right (by omega), eq,
        ite_eq_right (by omega), Nat.add_sub_cancel]
    have low : (bitsOf (r 10)).toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
    rw [eq]
    have goal : compactBig (bitsOf (r 10)) =
        if BitVec.setWidth 64 (BitVec.setWidth 32 (r 10)) &&& 8388608#64 = 0#64 then
          (((bitsOf (r 10)).toNat % 2 ^ 23 * 256 ^ e : Nat) : Int)
        else -(((bitsOf (r 10)).toNat % 2 ^ 23 * 256 ^ e : Nat) : Int) := by
      rw [compactBig, value]
      simp only [bit_eq, ite_not]
    rw [goal]
    clear goal value large
    generalize (bitsOf (r 10)).toNat % 2 ^ 23 = v at *
    go_run
    refine leads_branch (fun zero => ?_) fun some => ?_
    · have zero : v = 0 := by
        have := congrArg BitVec.toNat zero
        simp only [BitVec.toNat_ofNat] at this
        omega
      subst zero
      go_run 224
      refine leads_shift (S := S) (d := 0#64) (len := 0) rt big jumps code type ?_ frame spill
        (owned_empty 8) (apart_empty _ _) (apart_empty _ _) (Limbs.nil _ _) (by decide) link
        ?_ ?_ low ?_ (by omega) ?_ ?_ thread ?_ ?_ ?_
      · replace now := now.empty 0#64
        go_state
      all_goals simp only [↓readPut, readMemory]
      · rfl
      · rw [BitVec.ushiftRight_zero]
    · go_run
      go_call rt.newObject _ _ _ 8 8 with q heap ⟨fresh, obj, zeros⟩
      go_run 224
      refine leads_shift (S := S) (d := q 10) (len := 1) rt big jumps code type ?_ frame spill
        obj (by region) (by region) (Limbs.single ?_ ?_ (by omega)) (by decide) link ?_ ?_ low ?_
        (by omega) ?_ ?_ thread ?_ ?_ ?_
      · go_state
      all_goals try simp only [↓readPut, readMemory]
      · exact narrow low
      · rintro rfl
        exact some rfl
      · rw [BitVec.ushiftRight_zero]
        exact narrow low
      · rw [BitVec.ushiftRight_zero]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at small
    go_run
    rw [word_eq (not_lt.mp small)] at jumps code ⊢
    have value : compactWide (bitsOf (r 10)) = compactWord (bitsOf (r 10)) := by
      rw [compactWide, ite_eq_left (not_lt.mp small)]
    have low := word_lt (bitsOf (r 10))
    have goal : compactBig (bitsOf (r 10)) =
        if BitVec.setWidth 64 (BitVec.setWidth 32 (r 10)) &&& 8388608#64 = 0#64 then
          ((compactWord (bitsOf (r 10)) : Nat) : Int)
        else -((compactWord (bitsOf (r 10)) : Nat) : Int) := by
      rw [compactBig, value]
      simp only [bit_eq, ite_not]
    rw [goal]
    clear goal value
    generalize compactWord (bitsOf (r 10)) = v at *
    refine leads_branch (fun zero => ?_) fun some => ?_
    · have zero : v = 0 := by
        have := congrArg BitVec.toNat zero
        simp only [BitVec.toNat_ofNat] at this
        omega
      subst zero
      go_run 112
      refine leads_small (S := S) (d := 0#64) (len := 0) rt jumps code type ?_ frame spill
        (owned_empty 8) (apart_empty _ _) (Limbs.nil _ _) (by decide) link ?_ ?_ low ?_ ?_ thread
        ?_ ?_ ?_
      · replace now := now.empty 0#64
        go_state
      all_goals simp only [↓readPut, readMemory]
      · rw [BitVec.ushiftRight_zero]
    · go_run
      go_call rt.newObject _ _ _ 8 8 with q heap ⟨fresh, obj, zeros⟩
      go_run 112
      refine leads_small (S := S) (d := q 10) (len := 1) rt jumps code type ?_ frame spill
        obj (by region) (Limbs.single ?_ ?_ (by omega)) (by decide) link ?_ ?_ low ?_ ?_ thread
        ?_ ?_ ?_
      · go_state
      all_goals try simp only [↓readPut, readMemory]
      · rintro rfl
        exact some rfl
      · rw [BitVec.ushiftRight_zero]

end BtcLean.Impl.ISA.RV64.Chain
