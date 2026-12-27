import BtcLean.Impl.ISA.X86.Chain.BtcdNode
import BtcLean.Impl.ISA.X86.Chain.BtcdTime
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.Go.Divisor
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.X86.Chain.Go.RuleVerdict

/-!
  # The time warp rule in btcd on x86-64

  The first block of a difficulty period may be at most ten minutes earlier than
  its parent. The function assertNoTimeWarp gets the height of the block, the
  length of a period and both times.

  Checked claims:
  * `leads_noTimeWarp`: the function returns ErrTimewarpAttack exactly for such
    a block with an earlier time.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given count_ne_zero epoch)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}
  {f g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- assertNoTimeWarp gets a height, the interval and the two times. -/
theorem leads_noTimeWarp (rt : Runtime G)
    (code : Linked G.p BtcdHeaderAMD64.image m) (time : Linked G.p BtcdTimeAMD64.image m)
    (types : BtcdTypes S)
    (ready : Ready G S r m [(r 4 + 8#64, 56)] [] (G.deep + 32 + 120) (4 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    {n k t t' : Nat} (height : r 0 = BitVec.ofNat 64 n) (low : n < 2 ^ 31)
    (interval : r 3 = BitVec.ofNat 64 k) (pos : 0 < k) (few : k < 2 ^ 31)
    (nanos : r 1 = 0#64) (seconds : r 7 = BitVec.ofNat 64 (t + epoch)) (small : t < 2 ^ 32)
    (zone : r 6 = 0#64 ∨ r 6 = localZone)
    (nanos' : r 8 = 0#64) (seconds' : r 9 = BitVec.ofNat 64 (t' + epoch)) (small' : t' < 2 ^ 32)
    (zone' : r 10 = localZone) :
    Leads G.p G.lib ⟨btcdAMD64NoTimeWarpBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64NoTimeWarpBase, r, f, m, fs⟩ [(r 4 + 8#64, 56)] (4 * G.fee)
        fun q heap =>
        RuleVerdict G m heap q (if n % k = 0 ∧ t + 600 < t' then some 43 else none)) := by
  have flag := rt.flag
  have own : Within S.I (0xa42ba0#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have own' : Within S.I (0xaa25c0#64, 48) := types.time.own
  have size' : readLE S.start 0xaa25c0#64 8 = 24#64 := types.time.read 0 8 24 (by decide)
  xgo_start 112
  xgo_run
  rw [narrow_ofNat, ite_eq_right (divisor_some few pos)]
  xgo_run
  rw [narrow_ofNat, ite_eq_right (divisor_plain few)]
  xgo_run
  all_goals simp only [narrow_ofNat]
  on_goal 2 => exact .inr (divisor_plain few)
  on_goal 2 => exact divisor_some few pos
  rw [srem_small low few pos]
  by_cases first : n % k = 0
  · rw [first, ite_eq_left rfl]
    xgo_run
    have large : epoch < 2 ^ 61 := by decide
    xgo_call leads_timeAdd (v := 18446744073709551016#64) time with q heap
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
    xgo_run
    xgo_call leads_timeBefore time with q heap early
    rw [sum, mine] at early
    by_cases far : t + 600 < t'
    · rw [ite_eq_left (by omega)] at early
      rw [ite_eq_left ⟨trivial, far⟩]
      have slot : readLE heap (r 4 + 32#64) 8 = r 6 := by simp only [readMemory]
      have slot' : readLE heap (r 4 + 56#64) 8 = localZone := by simp only [readMemory]
      xgo_run
      rw [ite_eq_right (by rw [early]; decide)]
      xgo_run
      xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh, object, copy⟩
      have seen : readLE heap (q 0 + 16#64) 8 = 0#64 ∨
          readLE heap (q 0 + 16#64) 8 = localZone := by
        simpa only [readMemory, BitVec.add_assoc, addLiterals] using zone
      xgo_run
      xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨fresh', object', copy'⟩
      have seen' : readLE heap (v 0 + 16#64) 8 = localZone := by
        simp only [readMemory]
      xgo_run
      xgo_call rt.sprintf _ _ _ _ _ [(q 0, 24), (v 0, 24)] 2 with u heap ⟨text, fresh₂, string⟩
      · change Shown (reads G.p) 8 (_, 32)
        region
      · intro i lt
        interval_cases i
        · simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
          refine .time (by region) ?_ (by region)
          simpa only [readMemory] using seen
        · simp only [Nat.mul_one, Nat.reduceAdd, addLiterals, readMemory]
          refine .time (by region) ?_ (by region)
          exact .inr (by simp only [readMemory])
      xgo_run
      xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh₃, error, copy₃⟩
      xgo_run
      xgo_return
      refine .fail rfl (made _ (.head _)) error ?_
      simp only [↓readPut, readMemory]
    · rw [ite_eq_right (by omega)] at early
      rw [ite_eq_right fun both => far both.2]
      xgo_run
      rw [ite_eq_left early]
      xgo_run
      xgo_return
      exact .pass rfl rfl
  · have less := Nat.mod_lt n pos
    rw [ite_eq_right (divisor_some (by omega) (by omega)), ite_eq_right (by tauto)]
    xgo_run
    xgo_return
    exact .pass rfl rfl

end BtcLean.Impl.ISA.X86.Chain
