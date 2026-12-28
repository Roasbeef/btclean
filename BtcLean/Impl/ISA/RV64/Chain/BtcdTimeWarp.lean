import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.BtcdTables
import BtcLean.Impl.ISA.RV64.Chain.BtcdTime
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.RuleVerdict

/-!
  # The time warp rule in btcd on RV64

  The first block of a difficulty period may be at most ten minutes earlier than
  its parent. The function assertNoTimeWarp gets the height of the block, the
  length of a period and both times.

  Checked claims:
  * `leads_noTimeWarp`: the function returns ErrTimewarpAttack exactly for such
    a block with an earlier time.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

/-- The remainder of two positive 32-bit integers. -/
theorem remainder_word {n k : Nat} (low : n < 2 ^ 31) (pos : 0 < k) (few : k < 2 ^ 31) :
    BitVec.signExtend 64 (Wide.remainder true (BitVec.setWidth 32 (BitVec.ofNat 64 n))
      (BitVec.setWidth 32 (BitVec.ofNat 64 k))) = BitVec.ofNat 64 (n % k) := by
  have one : (BitVec.setWidth 32 (BitVec.ofNat 64 n)).toNat = n := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have two : (BitVec.setWidth 32 (BitVec.ofNat 64 k)).toNat = k := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have less : n % k < k := Nat.mod_lt _ pos
  have some : BitVec.setWidth 32 (BitVec.ofNat 64 k) ≠ 0 := fun zero => by
    have := congrArg BitVec.toNat zero
    rw [two] at this
    exact absurd this (by simpa using pos.ne')
  rw [← height_signed (n := n % k) (by omega), Wide.remainder, ite_eq_right some, ite_eq_left rfl]
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, BitVec.toInt_eq_toNat_of_lt (x := BitVec.setWidth 32 (BitVec.ofNat 64 n))
      (by omega), BitVec.toInt_eq_toNat_of_lt (x := BitVec.setWidth 32 (BitVec.ofNat 64 k))
      (by omega), one, two, BitVec.toInt_eq_toNat_of_lt]
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n % k < 2 ^ 32)]
    exact (Int.ofNat_tmod n k).symm
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

set_option maxRecDepth 65536 in
/-- assertNoTimeWarp gets a height, the interval and the two times. -/
theorem leads_noTimeWarp (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdHeaderRV64.image m) (time : Linked G.p BtcdTimeRV64.image m)
    (types : BtcdTypes S) (tables : BtcdTables G S)
    (ready : Ready G S r m [(r 2 + 8#64, 56)] [] (G.deep + 24 + 112) (4 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    {n k t t' : Nat} (height : r 10 = BitVec.ofNat 64 n) (low : n < 2 ^ 31)
    (interval : r 11 = BitVec.ofNat 64 k) (pos : 0 < k) (few : k < 2 ^ 31)
    (nanos : r 12 = 0#64) (seconds : r 13 = BitVec.ofNat 64 (t + epoch)) (small : t < 2 ^ 32)
    (zone : r 14 = 0#64 ∨ r 14 = localZone)
    (nanos' : r 15 = 0#64) (seconds' : r 16 = BitVec.ofNat 64 (t' + epoch)) (small' : t' < 2 ^ 32)
    (zone' : r 17 = localZone) :
    Leads G.p G.lib ⟨btcdRV64NoTimeWarpBase, r, m⟩
      (Returned G ⟨btcdRV64NoTimeWarpBase, r, m⟩ [(r 2 + 8#64, 56)] (4 * G.fee) fun q heap =>
        RuleVerdict G m heap q (if n % k = 0 ∧ t + 600 < t' then some 43 else none)) := by
  have flag := rt.flag
  have own : Within S.I (0x52c600#64, 48) := types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have own' : Within S.I (0x58c840#64, 48) := types.time.own
  have size' : readLE S.start 0x58c840#64 8 = 24#64 := types.time.read 0 8 24 (by decide)
  go_start 112
  go_run
  have some : BitVec.ofNat 64 k ≠ 0#64 := count_ne_zero (by omega) pos
  rw [height_signed few, ite_eq_right some]
  go_run
  rw [remainder_word low pos few]
  by_cases first : n % k = 0
  · rw [first, ite_eq_left rfl]
    go_run
    have large : epoch < 2 ^ 61 := by decide
    go_call leads_timeAdd (v := 18446744073709551016#64) time tables.billionInverse with q heap
      ⟨wall, ext, loc⟩
    · rw [stamp_toInt (by omega)]
      omega
    · rw [stamp_toInt (by omega)]
      omega
    have sum : (BitVec.ofNat 64 (t' + epoch) + 18446744073709551016#64).toInt =
        t' + epoch - 600 := by
      rw [toInt_later (s := -600) (by decide) (by rw [stamp_toInt (by omega)]; omega)
        (by rw [stamp_toInt (by omega)]; omega), stamp_toInt (by omega)]
      rfl
    have mine : (BitVec.ofNat 64 (t + epoch)).toInt = t + epoch := stamp_toInt (by omega)
    go_run
    go_call leads_timeBefore time with q heap early
    rw [sum, mine] at early
    by_cases far : t + 600 < t'
    · rw [ite_eq_left (by omega)] at early
      rw [ite_eq_left ⟨trivial, far⟩]
      have slot : readLE heap (r 2 + 32#64) 8 = r 14 := by simp only [readMemory]
      have slot' : readLE heap (r 2 + 56#64) 8 = localZone := by simp only [readMemory]
      go_run
      go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh, object, copy⟩
      have seen : readLE heap (q 10 + 16#64) 8 = 0#64 ∨
          readLE heap (q 10 + 16#64) 8 = localZone := by
        simpa only [readMemory, BitVec.add_assoc, addLiterals] using zone
      go_run
      go_call rt.convT _ _ _ 24 8 with v heap ⟨fresh', object', copy'⟩
      have seen' : readLE heap (v 10 + 16#64) 8 = localZone := by
        simp only [readMemory]
      go_run
      go_call rt.sprintf _ _ _ [(q 10, 24), (v 10, 24)] 2 with u heap ⟨text, fresh₂, string⟩
      · change Shown G.p.readable 8 (_, 32)
        region
      · intro i lt
        interval_cases i
        · simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
          refine .time (by region) ?_ (by region)
          simpa only [readMemory] using seen
        · simp only [Nat.mul_one, Nat.reduceAdd, addLiterals, readMemory]
          refine .time (by region) ?_ (by region)
          exact .inr (by simp only [readMemory])
      go_run
      go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh₃, error, copy₃⟩
      go_run
      go_return
      refine .fail rfl (made _ (.head _)) error ?_
      simp only [↓readPut, readMemory]
    · rw [ite_eq_right (by omega)] at early
      rw [ite_eq_right fun both => far both.2]
      go_run
      go_return
      exact .pass rfl rfl
  · have less := Nat.mod_lt n pos
    rw [ite_eq_right (count_ne_zero (by omega) (by omega)), ite_eq_right (by tauto)]
    go_run
    go_return
    exact .pass rfl rfl

end BtcLean.Impl.ISA.RV64.Chain
