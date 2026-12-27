import BtcLean.Impl.ISA.BlockImages.BtcdTimeAMD64
import BtcLean.Impl.ISA.RV64.Chain.BtcdTime
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf

/-!
  # The arithmetic of times in Go on x86-64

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

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain (toInt_later)
open BtcLean.Impl.ISA.RV64.Go (Given epoch)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

/-- The code returns a truth value in the low byte of RAX. -/
private theorem low_byte (x : Word) (b : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (blend 8 x b))) = b := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
    blend_read_8]

set_option maxRecDepth 65536 in
/-- `After` compares the times at RAX and RDI. -/
theorem leads_timeAfter (code : Linked G.p BtcdTimeAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [] 0 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24)) (one : r 0 = 0#64)
    (two : r 7 = 0#64) :
    Leads G.p G.lib ⟨btcdAMD64TimeAfterBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TimeAfterBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] 0 fun q _ =>
        BitVec.setWidth 8 (q 0) = if (r 6).toInt < (r 3).toInt then 1#8 else 0#8) := by
  xgo_leaf
  xgo_run
  refine leads_branch (fun less => ?_) fun more => ?_
  · xgo_run
    refine leads_branch (fun same => ?_) fun other => ?_
    · replace same := congrArg BitVec.toNat same
      xgo_run
      xgo_return
      rw [ite_eq_right (by omega), low_byte]
    · xgo_run
      xgo_return
      rw [ite_eq_right (by omega)]
      rfl
  · xgo_run
    xgo_return
    rw [ite_eq_left (by omega)]
    rfl

set_option maxRecDepth 65536 in
/-- `Before` compares the times at RAX and RDI. -/
theorem leads_timeBefore (code : Linked G.p BtcdTimeAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [] 0 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24)) (one : r 0 = 0#64)
    (two : r 7 = 0#64) :
    Leads G.p G.lib ⟨btcdAMD64TimeBeforeBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TimeBeforeBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] 0 fun q _ =>
        BitVec.setWidth 8 (q 0) = if (r 3).toInt < (r 6).toInt then 1#8 else 0#8) := by
  xgo_leaf
  xgo_run
  refine leads_branch (fun less => ?_) fun more => ?_
  · xgo_run
    refine leads_branch (fun same => ?_) fun other => ?_
    · replace same := congrArg BitVec.toNat same
      xgo_run
      xgo_return
      rw [ite_eq_right (by omega), low_byte]
    · xgo_run
      xgo_return
      rw [ite_eq_right (by omega)]
      rfl
  · xgo_run
    xgo_return
    rw [ite_eq_left (by omega)]
    rfl

set_option maxRecDepth 65536 in
/-- `Equal` compares the times at RAX and RDI. -/
theorem leads_timeEqual (code : Linked G.p BtcdTimeAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [] 0 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24)) (one : r 0 = 0#64)
    (two : r 7 = 0#64) :
    Leads G.p G.lib ⟨btcdAMD64TimeEqualBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TimeEqualBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] 0 fun q _ =>
        BitVec.setWidth 8 (q 0) = if r 3 = r 6 then 1#8 else 0#8) := by
  xgo_leaf
  xgo_run
  refine leads_branch (fun same => ?_) fun other => ?_
  · replace same := congrArg BitVec.toNat same
    xgo_run
    xgo_return
    rw [ite_eq_left (BitVec.eq_of_toNat_eq same), low_byte]
  · xgo_run
    xgo_return
    rw [ite_eq_right other]
    rfl

set_option maxRecDepth 65536 in
/-- `Add` adds a number of nanoseconds to a time. -/
theorem leads_timeAdd (code : Linked G.p BtcdTimeAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 32)] [] (G.deep + 32) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32)) (one : r 0 = 0#64)
    {v : Word} (two : r 7 = 7200000000000#64 ∧ v = 7200#64 ∨
      r 7 = 18446743473709551616#64 ∧ v = 18446744073709551016#64)
    (low : -2 ^ 62 ≤ (r 3).toInt) (high : (r 3).toInt < 2 ^ 62) :
    Leads G.p G.lib ⟨btcdAMD64TimeAddBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TimeAddBase, r, f, m, fs⟩ [(r 4 + 8#64, 32)] 0 fun q _ =>
        q 0 = 0#64 ∧ q 3 = r 3 + v ∧ q 1 = r 1) := by
  obtain ⟨two, rfl⟩ | ⟨two, rfl⟩ := two
  · xgo_start 24
    xgo_run
    simp only [show signedHighPart 4951760157141521100#64 7200000000000#64 = 1932735283200#64
      by decide, BitVec.reduceSShiftRight, BitVec.reduceSetWidth, BitVec.reduceSub,
      BitVec.reduceMul, BitVec.reduceSignExtend] at code ⊢
    xgo_run
    rw [ite_eq_left (show (r 3).toInt < (r 3 + 7200#64).toInt by
      rw [toInt_later (s := 7200) (by decide) (by omega) (by omega)]
      omega), ite_eq_left rfl]
    xgo_run
    xgo_run
    xgo_return
    exact ⟨trivial, trivial, trivial⟩
  · xgo_start 24
    xgo_run
    simp only [show signedHighPart 4951760157141521100#64 18446743473709551616#64 =
      18446743912648278015#64 by decide, BitVec.reduceSShiftRight, BitVec.reduceSetWidth,
      BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceSignExtend] at code ⊢
    xgo_run
    rw [ite_eq_right (show ¬(r 3).toInt < (r 3 + 18446744073709551016#64).toInt by
      rw [toInt_later (s := -600) (by decide) (by omega) (by omega)]
      omega), ite_eq_left rfl]
    xgo_run
    xgo_run
    xgo_return
    exact ⟨trivial, trivial, trivial⟩

end BtcLean.Impl.ISA.X86.Chain
