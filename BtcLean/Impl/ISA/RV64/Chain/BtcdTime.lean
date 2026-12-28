import BtcLean.Impl.ISA.BlockImages.BtcdTimeRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdTables
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf

/-!
  # The arithmetic of times in Go on RV64

  A time.Time has three words. The first one is zero if the time has no
  nanoseconds and no reading of the monotonic clock. The second one has the
  seconds since the year 1, and the third one has the time zone. All times of
  the block validation are of this kind.

  Checked claims:
  * `leads_timeAfter`, `leads_timeBefore`, `leads_timeEqual`: the functions
    compare the seconds.
  * `leads_timeAdd`: the function adds the two durations that the header checks
    use. These are two hours and minus ten minutes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- `After` compares the times at X10 and X13. -/
theorem leads_timeAfter (code : Linked G.p BtcdTimeRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [] 0 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24)) (one : r 10 = 0#64)
    (two : r 13 = 0#64) :
    Leads G.p G.lib ⟨btcdRV64TimeAfterBase, r, m⟩
      (Returned G ⟨btcdRV64TimeAfterBase, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q _ =>
        q 10 = if (r 14).toInt < (r 11).toInt then 1#64 else 0#64) := by
  go_leaf
  go_run
  refine leads_branch (fun less => ?_) fun more => ?_
  · go_run
    refine leads_branch (fun same => ?_) fun other => ?_
    · replace same := congrArg BitVec.toNat same
      go_run
      go_return
      rw [ite_eq_right (by omega)]
    · go_run
      go_return
      rw [ite_eq_right (by omega)]
  · go_run
    go_return
    rw [ite_eq_left (by omega)]

set_option maxRecDepth 65536 in
/-- `Before` compares the times at X10 and X13. -/
theorem leads_timeBefore (code : Linked G.p BtcdTimeRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [] 0 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24)) (one : r 10 = 0#64)
    (two : r 13 = 0#64) :
    Leads G.p G.lib ⟨btcdRV64TimeBeforeBase, r, m⟩
      (Returned G ⟨btcdRV64TimeBeforeBase, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q _ =>
        q 10 = if (r 11).toInt < (r 14).toInt then 1#64 else 0#64) := by
  go_leaf
  go_run
  refine leads_branch (fun less => ?_) fun more => ?_
  · go_run
    refine leads_branch (fun same => ?_) fun other => ?_
    · replace same := congrArg BitVec.toNat same
      go_run
      go_return
      rw [ite_eq_right (by omega)]
    · go_run
      go_return
      rw [ite_eq_right (by omega)]
  · go_run
    go_return
    rw [ite_eq_left (by omega)]

set_option maxRecDepth 65536 in
/-- `Equal` compares the times at X10 and X13. -/
theorem leads_timeEqual (code : Linked G.p BtcdTimeRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [] 0 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24)) (one : r 10 = 0#64)
    (two : r 13 = 0#64) :
    Leads G.p G.lib ⟨btcdRV64TimeEqualBase, r, m⟩
      (Returned G ⟨btcdRV64TimeEqualBase, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q _ =>
        q 10 = if r 11 = r 14 then 1#64 else 0#64) := by
  go_leaf
  go_run
  refine leads_branch (fun same => ?_) fun other => ?_
  · replace same := congrArg BitVec.toNat same
    go_run
    go_return
    rw [ite_eq_left (BitVec.eq_of_toNat_eq same)]
  · go_run
    go_return
    rw [ite_eq_right other]

/-- A number of seconds since 1970 that is not too large. -/
theorem stamp_toInt {n : Nat} (small : n < 2 ^ 61) :
    (BitVec.ofNat 64 (n + epoch)).toInt = n + epoch := by
  have big : epoch < 2 ^ 61 := by decide
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  omega

/-- A sum in the range of a signed word. -/
theorem toInt_later {x v : Word} {s : Int} (eq : v.toInt = s) (low : -2 ^ 63 ≤ x.toInt + s)
    (high : x.toInt + s < 2 ^ 63) : (x + v).toInt = x.toInt + s := by
  rw [BitVec.toInt_add, eq, Int.bmod_eq_of_le (by omega) (by omega)]

set_option maxRecDepth 65536 in
/-- `Add` adds a number of nanoseconds to a time. -/
theorem leads_timeAdd (code : Linked G.p BtcdTimeRV64.image m)
    (inverse : Table G S btcdRV64BillionInverseBase btcdRV64BillionInverse)
    (ready : Ready G S r m [(r 2 + 8#64, 32)] [] (G.deep + 24) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32)) (one : r 10 = 0#64)
    {v : Word} (two : r 13 = 7200000000000#64 ∧ v = 7200#64 ∨
      r 13 = 18446743473709551616#64 ∧ v = 18446744073709551016#64)
    (low : -2 ^ 62 ≤ (r 11).toInt) (high : (r 11).toInt < 2 ^ 62) :
    Leads G.p G.lib ⟨btcdRV64TimeAddBase, r, m⟩
      (Returned G ⟨btcdRV64TimeAddBase, r, m⟩ [(r 2 + 8#64, 32)] 0 fun q _ =>
        q 10 = 0#64 ∧ q 11 = r 11 + v ∧ q 12 = r 12) := by
  have own : Within S.I (0x5e2b68#64, 8) := inverse.constant.own
  have shown : Shown G.p.readable 8 (0x5e2b68#64, 8) := inverse.shown
  have value : readLE S.start 0x5e2b68#64 8 = 0x44b82fa09b5a52cc#64 :=
    inverse.constant.read 0 8 0x44b82fa09b5a52cc (by decide)
  obtain ⟨two, rfl⟩ | ⟨two, rfl⟩ := two
  all_goals
    go_start 24
    go_run
    simp only [BitVec.reduceHShiftRight, BitVec.reduceSShiftRight, BitVec.reduceSetWidth,
      BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceSignExtend] at code ⊢
    go_run
  · rw [ite_eq_left (show (r 11).toInt < (r 11 + 7200#64).toInt by
      rw [toInt_later (s := 7200) (by decide) (by omega) (by omega)]
      omega), ite_eq_left rfl]
    go_run
    go_run
    go_return
    exact ⟨trivial, trivial, trivial⟩
  · rw [ite_eq_right (show ¬(r 11).toInt < (r 11 + 18446744073709551016#64).toInt by
      rw [toInt_later (s := -600) (by decide) (by omega) (by omega)]
      omega), ite_eq_left rfl]
    go_run
    go_run
    go_return
    exact ⟨trivial, trivial, trivial⟩

end BtcLean.Impl.ISA.RV64.Chain
