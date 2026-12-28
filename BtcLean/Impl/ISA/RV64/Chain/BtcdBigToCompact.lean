import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.EncodeWord
import BtcLean.Impl.ISA.RV64.Chain.Go.BigArithmetic
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Prefix
import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # BigToCompact in btcd on RV64

  The function encodes a target. It takes the first three bytes of the number
  as the mantissa. For a number of more than three bytes it shifts a copy to
  the right. The sign bit of the mantissa moves the last byte out.

  Checked claims:
  * `leads_bigToCompact`: the function returns the encoding of `getCompact` for
    every number of at most 64 words that is not negative.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Go Wide

variable {G : Program} {S : Given} {m heap : Memory} {r q : Nat → Word} {d : Word}
  {len cap cost k : Nat} {z : Int}

set_option maxRecDepth 65536 in
/-- The code that packs the encoding. -/
private theorem leads_pack (code : Linked G.p BtcdWorkRV64.image heap)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 8)], cost, m⟩ (r 2 + 18446744073709551496#64) G.deep
      [(r 2 + 18446744073709551496#64, 120), (r 2 + 8#64, 8)]
      [(r 2 + 18446744073709551496#64, 120), (r 2 + 8#64, 8), (r 10, 32), (d, 8 * cap)]
      [] k heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551496#64, 120))
    (shown : Shown G.p.readable 8 (r 10, 32)) (big : Big heap (r 10) d len cap z)
    (pos : 0 < z) (few : cap ≤ 64)
    (link : (r 1).toNat % 2 = 0)
    (back : readLE heap (r 2 + 18446744073709551496#64) 8 = r 1)
    (top : q 2 = r 2 + 18446744073709551496#64) (thread : q 27 = G.thread)
    (thread' : r 27 = G.thread) (at_ : q 5 = r 10)
    (mant : q 6 = BitVec.ofNat 64 (rawMantissa z.toNat))
    (expo : q 11 = BitVec.ofNat 64 (byteLength z.toNat)) :
    Leads G.p G.lib ⟨0x2dba2a#64, q, heap⟩
      (Returned G ⟨btcdRV64BigToCompactBase, r, m⟩ [(r 2 + 8#64, 8)] cost fun q _ =>
        bitsOf (q 10) = getCompact z.toNat) := by
  have size := big.size
  have sign := big.sign
  have small := rawMantissa_lt z.toNat
  have some : len ≠ 0 := fun zero => pos.ne' (big.zero_iff.mp zero)
  rw [ite_eq_right (by omega)] at sign
  have count : BitVec.ofNat 64 len ≠ 0#64 := 
    count_ne_zero (by have := big.limbs.fit; omega) (Nat.pos_of_ne_zero some)
  go_run
  refine leads_branch (fun low => ?_) fun high => ?_
  · go_run
    refine leads_branch (fun zero => absurd zero count) fun _ => ?_
    go_run
    go_return
    exact pack_low ((top_bit small).mp low)
  · go_run
    refine leads_branch (fun zero => absurd zero count) fun _ => ?_
    go_run
    go_return
    exact pack_high fun low => high ((top_bit small).mpr low)

/-- A number has at most eight bytes for each word. -/
theorem byteLength_limbs {t : Nat} (limbs : Limbs m d len cap t) : byteLength t ≤ 8 * len := by
  have := Nat.size_le.mpr limbs.lt
  unfold byteLength
  omega

set_option maxRecDepth 65536 in
/-- The code that copies the integer to a new slice and shifts the copy. -/
private theorem leads_copied (rt : Runtime G) (math : BigArithmetic G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdWorkRV64.image heap)
    {c : Nat} {u : Word}
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 8)], cost, m⟩ (r 2 + 18446744073709551496#64) G.deep
      [(u, 8 * c), (r 2 + 18446744073709551496#64, 120), (r 2 + 8#64, 8)]
      [(u, 8 * c), (r 2 + 18446744073709551496#64, 120), (r 2 + 8#64, 8), (r 10, 32),
        (d, 8 * cap)] [(u, 8 * c)] G.fee heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551496#64, 120))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (slice : Owned G.p.readable G.p.writable 8 (u, 8 * c))
    (new : Away (u, 8 * c) [(r 2 + 18446744073709551496#64, 120), (r 2 + 8#64, 8), (r 10, 32),
      (d, 8 * cap)])
    (away : Away (r 2 + 18446744073709551496#64, 120) [(r 2 + 8#64, 8), (r 10, 32), (d, 8 * cap)])
    (shown : Shown G.p.readable 8 (r 10, 32)) (words : Shown G.p.readable 8 (d, 8 * cap))
    (big : Big heap (r 10) d len cap z) (pos : 0 < z) (few : cap ≤ 64) (fits : len ≤ c)
    (most : c ≤ 4096) (many : ¬byteLength z.toNat ≤ 3)
    (link : (r 1).toNat % 2 = 0)
    (back : readLE heap (r 2 + 18446744073709551496#64) 8 = r 1)
    (kept : readLE heap (r 2 + 8#64) 8 = r 10)
    (slot : readLE heap (r 2 + 18446744073709551560#64) 8 = BitVec.ofNat 64 (byteLength z.toNat))
    (top : q 2 = r 2 + 18446744073709551496#64) (thread : q 27 = G.thread)
    (thread' : r 27 = G.thread)
    (at7 : q 7 = d) (at8 : q 8 = BitVec.ofNat 64 len) (at9 : q 9 = BitVec.ofNat 64 len)
    (at10 : q 10 = u)
    (at12 : q 12 = BitVec.ofNat 64 c) :
    Leads G.p G.lib ⟨0x2db9d0#64, q, heap⟩
      (Returned G ⟨btcdRV64BigToCompactBase, r, m⟩ [(r 2 + 8#64, 8)] cost fun q _ =>
        bitsOf (q 10) = getCompact z.toNat) := by
  have still := now.world.still
  have skirts := now.skirts
  have some : len ≠ 0 := fun zero => pos.ne' (big.zero_iff.mp zero)
  have fit := big.limbs.fit
  have start := big.ptr
  have length := big.size
  have sign := big.sign
  rw [ite_eq_right (by omega)] at sign
  go_run
  rw [ite_eq_right (lt_irrefl _)]
  go_run
  rw [ite_eq_right (ne_of_apart (n := 8 * c) (k := 8 * cap) (by region) (by omega) (by omega))]
  go_run
  rw [count_shift]
  have target := owned_prefix (i := 1) (k := 8 * len) slice (by omega) (by decide)
  have source := shown_prefix (i := 1) (k := 8 * len) words (by omega) (by decide)
  refine leads_have (fun heap => Big heap (r 10) d len cap z)
    (big.same (by region) (by region)) fun old => ?_
  go_call rt.memmove _ _ _ (8 * len) with q heap copy
  have limbs : Limbs heap u len c z.natAbs :=
    ⟨fits, by omega, copy.number.trans old.limbs.value, old.limbs.high⟩
  go_run
  refine leads_have (fun heap => Big heap (r 2 + 18446744073709551584#64) u len c z)
    ⟨?_, ?_, ?_, ?_, limbs.same (by region)⟩ fun copied => ?_
  · simp only [readMemory]
    rw [ite_eq_right (by omega)]
    rfl
  · simp only [readMemory, BitVec.add_assoc, addLiterals]
  · simp only [readMemory, BitVec.add_assoc, addLiterals]
  · simp only [readMemory, BitVec.add_assoc, addLiterals]
  go_call math.rsh _ _ _ u len c z with q heap ⟨same, d', len', cap', less, fresh, slice', big'⟩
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
  go_run 330
  refine leads_pack (S := S) (len := len) (d := d) (cap := cap) (z := z) (k := 0) code ?_ frame
    shown ?_ pos few link ?_ ?_ ?_ thread' ?_ ?_ ?_
  · go_state
  · exact big.same (by region) (by region)
  all_goals simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- BigToCompact encodes a number that is not negative. -/
theorem leads_bigToCompact (rt : Runtime G) (math : BigArithmetic G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdWorkRV64.image m)
    (types : BtcdTypes S)
    (ready : Ready G S r m [(r 2 + 8#64, 8)] [(r 10, 32), (d, 8 * cap)] (G.deep + 120)
      (4 * G.fee + 1088))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (shown : Shown G.p.readable 8 (r 10, 32)) (words : Shown G.p.readable 8 (d, 8 * cap))
    (big : Big m (r 10) d len cap z) (pos : 0 ≤ z) (few : cap ≤ 64) :
    Leads G.p G.lib ⟨btcdRV64BigToCompactBase, r, m⟩
      (Returned G ⟨btcdRV64BigToCompactBase, r, m⟩ [(r 2 + 8#64, 8)] (4 * G.fee + 1088) fun q _ =>
        bitsOf (q 10) = getCompact z.toNat) := by
  have flag := rt.flag
  have own : Within S.I (0x4b2d20#64, 48) := types.limb.own
  have size : readLE S.start 0x4b2d20#64 8 = 8#64 := types.limb.read 0 8 8 (by decide)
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
  go_start 120
  go_run
  refine leads_branch (fun zero => ?_) fun some => ?_
  · go_run
    go_return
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
    go_run
    refine leads_have (fun heap => Big heap (r 10) d len cap z)
      (big.same (by region) (by region)) fun big' => ?_
    go_call math.bytes _ _ _ d len cap z with q heap out
    replace big := big.same (heap := heap) (by region) (by region)
    clear big'
    rw [whole] at out
    change q 11 = BitVec.ofNat 64 (byteLength z.toNat) at out
    go_run
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine leads_branch (fun many => ?_) fun few' => ?_
    · go_run
      rw [ite_eq_right (ne_of_apart (n := 32) (k := 32) (by region) (by decide) (by decide))]
      go_run
      refine leads_branch (fun _ => ?_) fun zero => ?_
      swap
      · exact absurd ((count_lt (a := 0) (by decide) (by omega)).mpr (by omega)) zero
      go_run
      refine leads_branch (fun single => ?_) fun more => ?_
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show len ≠ 0 by omega)
        rw [count_pred] at single
        obtain rfl : n = 0 := by
          by_contra some
          exact count_ne_zero (by omega) (Nat.pos_of_ne_zero some) single
        go_run
        go_call rt.makeSlice _ _ _ 8 1 1 8 with u heap ⟨new, slice, _⟩
        go_run 240
        refine leads_copied (S := S) (len := 1) (d := d) (cap := cap) (z := z) (u := u 10)
          (c := 1) rt math jumps code ?_ frame spill ?_ ?_ away shown words ?_ (by omega) few
          (by omega) (by omega) (not_le.mpr many) link ?_ ?_ ?_ ?_ ?_ thread' ?_ ?_ ?_ ?_ ?_
        · go_state
        · exact slice
        · region
        · exact big.same (by region) (by region)
        all_goals simp only [↓readPut, readMemory]
      · go_run
        simp only [← BitVec.ofNat_add] at jumps code ⊢
        go_call rt.makeSlice _ _ _ 8 len (len + 4) 8 with u heap ⟨new, slice, _⟩
        go_run 240
        refine leads_copied (S := S) (len := len) (d := d) (cap := cap) (z := z) (u := u 10)
          (c := len + 4) rt math jumps code ?_ frame spill ?_ ?_ away shown words ?_ (by omega) few
          (by omega) (by omega) (not_le.mpr many) link ?_ ?_ ?_ ?_ ?_ thread' ?_ ?_ ?_ ?_ ?_
        · go_state
        · exact slice
        · region
        · exact big.same (by region) (by region)
        all_goals simp only [↓readPut, readMemory]
    · have tiny : z.toNat < 2 ^ 24 := (lt_pow_byteLength _).trans_le
        (Nat.pow_le_pow_right (n := 256) (j := 3) (by decide) (by omega))
      obtain ⟨rfl, word⟩ := limb_word limbs (by omega) (by omega)
      go_run 330
      rw [left_amount (not_lt.mp few'), raw_small (not_lt.mp few')]
      refine leads_pack (S := S) (len := 1) (d := d) (cap := cap) (z := z)
        (k := 3 * G.fee + 1088) code ?_ frame
        shown ?_ (by omega) few link ?_ ?_ ?_ thread ?_ ?_ ?_
      · go_state
      · exact big.same (by region) (by region)
      all_goals simp only [↓readPut, readMemory]

end BtcLean.Impl.ISA.RV64.Chain
