import BtcLean.Impl.ISA.BlockImages.BtcdWorkAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.EncodeWord
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.BigArithmetic
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Prefix
import BtcLean.Impl.ISA.X86.Chain.Go.Runtime
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # BigToCompact in btcd on x86-64

  The function encodes a target. It takes the first three bytes of the number
  as the mantissa. For a number of more than three bytes it shifts a copy to
  the right. The sign bit of the mantissa moves the last byte out.

  Checked claims:
  * `leads_bigToCompact`: the function returns the encoding of `getCompact` for
    every number of at most 64 words that is not negative.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Big Given Limbs Now count_lt count_ne_zero count_shift owned_prefix shown_prefix)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open BtcLean.Impl.ISA.RV64.Chain
open Go Wide

variable {G : Program} {S : Given} {m heap : Memory} {r q : Nat → Word} {d : Word}
  {f g : Flags} {fs : Word} {len cap cost k : Nat} {z : Int}

/-- The mantissa of a number with at most three bytes. The shift has 32 bits. -/
private theorem raw_narrow {t : Nat} (few : byteLength t ≤ 3) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 t) <<<
      (((-(BitVec.ofNat 64 (byteLength t) + 18446744073709551613#64)) <<< 3).toNat % 32)) =
      BitVec.ofNat 64 (rawMantissa t) := by
  have small := rawMantissa_lt t
  have amount : ((-(BitVec.ofNat 64 (byteLength t) + 18446744073709551613#64)) <<< 3).toNat %
      32 = 8 * (3 - byteLength t) := by
    generalize byteLength t = b at few ⊢
    interval_cases b <;> decide
  rw [rawMantissa, ite_eq_left few] at small ⊢
  have less : t ≤ t * 256 ^ (3 - byteLength t) := Nat.le_mul_of_pos_right _ (by positivity)
  rw [amount]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, pow_mul, show 2 ^ 8 = 256 from rfl,
    Nat.mod_eq_of_lt (a := t) (by omega), Nat.mod_eq_of_lt (a := t) (by omega)]
  omega

/-- The code tests the sign bit of the mantissa twice, with BT and with TEST. -/
private theorem pack_word (t : Nat) :
    bitsOf (BitVec.setWidth 64
      ((if BitVec.setWidth 32 (BitVec.ofNat 64 (rawMantissa t)) &&& 8388608#32 = 0#32 then
          BitVec.setWidth 32 (BitVec.ofNat 64 (rawMantissa t))
        else BitVec.setWidth 32 (BitVec.ofNat 64 (rawMantissa t)) >>> 8) |||
      BitVec.setWidth 32 ((BitVec.setWidth 64
          (if (BitVec.setWidth 32 (BitVec.ofNat 64 (rawMantissa t))).getLsbD 23 = true then 1#8
            else 0#8) +
        BitVec.ofNat 64 (byteLength t)) <<< 24))) = getCompact t := by
  have bit : (BitVec.setWidth 32 (BitVec.ofNat 64 (rawMantissa t))).getLsbD 23 = true ↔
      ¬rawMantissa t < 2 ^ 23 := by
    rw [← top_bit (rawMantissa_lt t), show 8388608#64 = BitVec.twoPow 64 23 from rfl,
      BitVec.and_twoPow, BitVec.getLsbD_setWidth]
    cases (BitVec.ofNat 64 (rawMantissa t)).getLsbD 23 <;> decide
  have test : BitVec.setWidth 32 (BitVec.ofNat 64 (rawMantissa t)) &&& 8388608#32 = 0#32 ↔
      rawMantissa t < 2 ^ 23 := by
    rw [← not_iff_not, ← bit, show 8388608#32 = BitVec.twoPow 32 23 from rfl, BitVec.and_twoPow]
    cases (BitVec.setWidth 32 (BitVec.ofNat 64 (rawMantissa t))).getLsbD 23 <;> decide
  have again (x : BitVec 32) : BitVec.setWidth 32 (BitVec.signExtend 64 x) = x := by
    ext i small
    rw [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend, ite_eq_left small,
      decide_eq_true (show i < 64 by omega), Bool.true_and, BitVec.getLsbD_eq_getElem small]
  by_cases low : rawMantissa t < 2 ^ 23
  · rw [ite_eq_left (test.mpr low), ite_eq_right (fun h => bit.mp h low), ← pack_low low]
    unfold RV64.Chain.bitsOf
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, BitVec.setWidth_or,
      show BitVec.setWidth 64 0#8 = 0#64 from rfl, BitVec.zero_add]
  · rw [ite_eq_right (low ∘ test.mp), ite_eq_left (bit.mpr low), ← pack_high low]
    unfold RV64.Chain.bitsOf
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, BitVec.setWidth_or,
      show BitVec.setWidth 64 1#8 = 1#64 from rfl, BitVec.add_comm,
      again]

set_option maxRecDepth 65536 in
/-- The code that packs the encoding. -/
private theorem leads_pack (code : Linked G.p BtcdWorkAMD64.image heap)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [(r 0, 32), (d, 8 * cap)] (G.deep + 128) cost)
    (mid : Midway G 120 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 8)], cost, m⟩ (r 4 + 18446744073709551488#64) G.deep
      [(r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8)]
      [(r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8), (r 0, 32), (d, 8 * cap), (r 4, 8)]
      [] k heap)
    (shown : Shown (reads G.p) 8 (r 0, 32)) (big : Big heap (r 0) d len cap z)
    (pos : 0 < z) (few : cap ≤ 64) (at_ : q 2 = r 0)
    (mant : q 6 = BitVec.ofNat 64 (rawMantissa z.toNat))
    (expo : q 3 = BitVec.ofNat 64 (byteLength z.toNat)) :
    Leads G.p G.lib ⟨0x7a0b8a#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64BigToCompactBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] cost fun q _ =>
        bitsOf (q 0) = getCompact z.toNat) := by
  have size := big.size
  have sign := big.sign
  have small := rawMantissa_lt z.toNat
  have some : len ≠ 0 := fun zero => pos.ne' (big.zero_iff.mp zero)
  rw [ite_eq_right (by omega)] at sign
  have count : BitVec.ofNat 64 len ≠ 0#64 :=
    count_ne_zero (by have := big.limbs.fit; omega) (Nat.pos_of_ne_zero some)
  xgo_resume 120
  xgo_run
  refine leads_branch (fun low => ?_) fun high => ?_
  · exact absurd low count
  · xgo_run
    xgo_return
    exact pack_word _

/-- A number has at most eight bytes for each word. -/
theorem byteLength_limbs {t : Nat} (limbs : Limbs m d len cap t) : byteLength t ≤ 8 * len := by
  have := Nat.size_le.mpr limbs.lt
  unfold byteLength
  omega

set_option maxRecDepth 65536 in
/-- The code that copies the integer to a new slice and shifts the copy. -/
private theorem leads_copied (rt : Runtime G) (math : BigArithmetic G)
    (code : Linked G.p BtcdWorkAMD64.image heap)
    {c : Nat} {u : Word}
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [(r 0, 32), (d, 8 * cap)] (G.deep + 128) cost)
    (mid : Midway G 120 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 8)], cost, m⟩ (r 4 + 18446744073709551488#64) G.deep
      [(u, 8 * c), (r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8)]
      [(u, 8 * c), (r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8), (r 0, 32),
        (d, 8 * cap), (r 4, 8)] [(u, 8 * c)] G.fee heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (slice : Owned (reads G.p) (writes G.p) 8 (u, 8 * c))
    (shown : Shown (reads G.p) 8 (r 0, 32)) (words : Shown (reads G.p) 8 (d, 8 * cap))
    (big : Big heap (r 0) d len cap z) (pos : 0 < z) (few : cap ≤ 64) (fits : len ≤ c)
    (most : c ≤ 4096) (many : ¬byteLength z.toNat ≤ 3)
    (kept : readLE heap (r 4 + 8#64) 8 = r 0)
    (slot : readLE heap (r 4 + 18446744073709551552#64) 8 = BitVec.ofNat 64 (byteLength z.toNat))
    (at0 : q 0 = r 4 + 18446744073709551576#64) (at1 : q 1 = BitVec.ofNat 64 len)
    (at2 : q 2 = r 0) (at3 : q 3 = BitVec.ofNat 64 (byteLength z.toNat)) (at6 : q 6 = d)
    (at7 : q 7 = BitVec.ofNat 64 len) (at8 : q 8 = u) (at9 : q 9 = BitVec.ofNat 64 c) :
    Leads G.p G.lib ⟨0x7a0af7#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64BigToCompactBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] cost fun q _ =>
        bitsOf (q 0) = getCompact z.toNat) := by
  xgo_resume 120
  have some : len ≠ 0 := fun zero => pos.ne' (big.zero_iff.mp zero)
  have fit := big.limbs.fit
  have start := big.ptr
  have length := big.size
  have sign := big.sign
  rw [ite_eq_right (by omega)] at sign
  xgo_run
  rw [ite_eq_right (ne_of_apart (n := 8 * c) (k := 8 * cap) (by region) (by omega) (by omega))]
  xgo_run
  rw [count_shift]
  have target := owned_prefix (i := 1) (k := 8 * len) slice (by omega) (by decide)
  have source := shown_prefix (i := 1) (k := 8 * len) words (by omega) (by decide)
  refine leads_have (fun heap => Big heap (r 0) d len cap z)
    (big.same (by region) (by region)) fun old => ?_
  xgo_call rt.memmove _ _ _ _ _ (8 * len) with q heap copy
  have limbs : Limbs heap u len c z.natAbs :=
    ⟨fits, by omega, copy.number.trans old.limbs.value, old.limbs.high⟩
  xgo_run
  refine leads_have (fun heap => Big heap (r 4 + 18446744073709551576#64) u len c z)
    ⟨?_, ?_, ?_, ?_, limbs.same (by region)⟩ fun copied => ?_
  · simp only [readMemory]
    rw [ite_eq_right (by omega)]
    rfl
  · simp only [readMemory, BitVec.add_assoc, addLiterals]
  · simp only [readMemory, BitVec.add_assoc, addLiterals]
  · simp only [readMemory, BitVec.add_assoc, addLiterals]
  xgo_call math.rsh _ _ _ _ _ u len c z with q heap
    ⟨same, d', len', cap', less, fresh, slice', big'⟩
  have whole : z.natAbs = z.toNat := by omega
  have short := byteLength_limbs (whole ▸ big.limbs)
  rw [right_amount many (by omega)] at big'
  have small := rawMantissa_lt z.toNat
  have limbs' := big'.limbs
  rw [raw_shift pos.le many] at limbs'
  obtain ⟨rfl, word⟩ := limb_word limbs' (raw_ne_zero (by omega)) (by omega)
  have first := owned_prefix (i := 8) (k := 8) slice' (by have := limbs'.fit; omega) (by decide)
  have start' := big'.ptr
  have length' := big'.size
  simp only [BitVec.add_assoc, addLiterals] at start' length'
  replace big := big.same (heap := heap) (by region) (by region)
  xgo_run 490
  refine leads_pack (S := S) (len := len) (d := d) (cap := cap) (z := z) (k := 0) code ready ?_ ?_
    shown ?_ pos few ?_ ?_ ?_
  · xgo_midway
  · go_state
  · exact big.same (by region) (by region)
  all_goals simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- BigToCompact encodes a number that is not negative. -/
theorem leads_bigToCompact (rt : Runtime G) (math : BigArithmetic G)
    (code : Linked G.p BtcdWorkAMD64.image m)
    (types : BtcdTypes S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [(r 0, 32), (d, 8 * cap)] (G.deep + 128)
      (4 * G.fee + 1088))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (shown : Shown (reads G.p) 8 (r 0, 32)) (words : Shown (reads G.p) 8 (d, 8 * cap))
    (big : Big m (r 0) d len cap z) (pos : 0 ≤ z) (few : cap ≤ 64) :
    Leads G.p G.lib ⟨btcdAMD64BigToCompactBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64BigToCompactBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] (4 * G.fee + 1088)
        fun q _ =>
        bitsOf (q 0) = getCompact z.toNat) := by
  have flag := rt.flag
  have own : Within S.I (0x9c9840#64, 48) := types.limb.own
  have size : readLE S.start 0x9c9840#64 8 = 8#64 := types.limb.read 0 8 8 (by decide)
  have length := big.size
  have start := big.ptr
  have sign := big.sign
  have fit := big.limbs.fit
  have low := rawMantissa_lt z.toNat
  have whole : z.natAbs = z.toNat := by omega
  have limbs := big.limbs
  rw [whole] at limbs
  have short := byteLength_limbs limbs
  rw [ite_eq_right (by omega)] at sign
  have thread' := ready.thread
  xgo_start 120
  xgo_run
  refine leads_branch (fun zero => ?_) fun some => ?_
  · xgo_run
    xgo_return
    have none : z = 0 := big.zero_iff.mp (by
      have := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat] at this
      change len % 2 ^ 64 = 0 at this
      omega)
    subst none
    exact pack_zero
  · have some : len ≠ 0 := by
      rintro rfl
      exact some rfl
    have ne : z ≠ 0 := fun zero => some (big.zero_iff.mpr zero)
    xgo_run
    refine leads_have (fun heap => Big heap (r 0) d len cap z)
      (big.same (by region) (by region)) fun big' => ?_
    xgo_call math.bytes _ _ _ _ _ d len cap z with q heap out
    replace big := big.same (heap := heap) (by region) (by region)
    clear big'
    rw [whole] at out
    change q 3 = BitVec.ofNat 64 (byteLength z.toNat) at out
    xgo_run
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine leads_branch (fun many => ?_) fun few' => ?_
    · xgo_run
      rw [ite_eq_right (ne_of_apart (n := 32) (k := 32) (by region) (by decide) (by decide))]
      xgo_run
      refine leads_branch (fun _ => ?_) fun zero => ?_
      swap
      · exact absurd ((count_lt (a := 0) (by decide) (by omega)).mpr (by omega)) zero
      xgo_run
      refine leads_branch (fun single => ?_) fun more => ?_
      · obtain rfl : len = 1 := by
          have := congrArg BitVec.toNat single
          simp only [BitVec.toNat_ofNat] at this
          omega
        xgo_run
        xgo_call rt.makeSlice _ _ _ _ _ 8 1 1 8 with u heap ⟨new, slice, _⟩
        xgo_run 343
        refine leads_copied (S := S) (len := 1) (d := d) (cap := cap) (z := z) (u := u 0)
          (c := 1) rt math code ready ?_ ?_ spill slice shown words ?_ (by omega) few
          (by omega) (by omega) (not_le.mpr many) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · xgo_midway
        · go_state
        · exact big.same (by region) (by region)
        all_goals simp only [↓readPut, readMemory]
      · xgo_run
        simp only [← BitVec.ofNat_add] at code ⊢
        xgo_call rt.makeSlice _ _ _ _ _ 8 len (len + 4) 8 with u heap ⟨new, slice, _⟩
        xgo_run 343
        refine leads_copied (S := S) (len := len) (d := d) (cap := cap) (z := z) (u := u 0)
          (c := len + 4) rt math code ready ?_ ?_ spill slice shown words ?_ (by omega) few
          (by omega) (by omega) (not_le.mpr many) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · xgo_midway
        · go_state
        · exact big.same (by region) (by region)
        all_goals simp only [↓readPut, readMemory]
    · have tiny : z.toNat < 2 ^ 24 := (lt_pow_byteLength _).trans_le
        (Nat.pow_le_pow_right (n := 256) (j := 3) (by decide) (by omega))
      obtain ⟨rfl, word⟩ := limb_word limbs (by omega) (by omega)
      xgo_run 490
      rw [raw_narrow (not_lt.mp few')]
      refine leads_pack (S := S) (len := 1) (d := d) (cap := cap) (z := z)
        (k := 3 * G.fee + 1088) code ready ?_ ?_ shown ?_ (by omega) few ?_ ?_ ?_
      · xgo_midway
      · go_state
      · exact big.same (by region) (by region)
      all_goals simp only [↓readPut, readMemory]

end BtcLean.Impl.ISA.X86.Chain
