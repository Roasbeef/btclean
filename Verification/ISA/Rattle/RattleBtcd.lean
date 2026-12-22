import RattleReturn
import RattleMemoryAlignment
import BtcLean.Impl.ISA.X86.Finality

/-!
  # The pinned btcd finality helper through RET in Rattle

  The Go entry registers supply the height and the two words of
  time.Time. The only store in the helper spills the old RSI. The
  caller address must lie outside the function, so the checked RET
  cannot be followed by another instruction of the helper.

  Checked claims:
  * Every model run under the stated memory responder returns the
    transaction finality Boolean in RAX and restores the caller PC.
  * The checked path and the processor cycles have the same endpoint.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd BtcLean.Impl.ISA.FinalityImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.Btcd.RiscV (readLE store64 Heap Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- For any represented transaction and clock the linked Go helper
executes finitely through its first return. Rattle reads the saved
caller and returns the specified finality word under both dialects. -/
theorem btcd_finality (p : Permissions)
    (body : TxBody) (ctx : TxContext) (clock : LockTimeClock)
    (r : Nat → Word) (m : Memory) (fs : Word)
    (mapped : Mapped btcdAMD64Entry btcdAMD64 m)
    (apart : Apart (r 4 + 40) btcdAMD64Entry btcdAMD64.size)
    (heap : Heap m (r 4 + 40) (r 0) body.lockTime.toBitVec
      (body.inputs.val.map (·.sequence.toBitVec)))
    (ex : UserSpan p.executable btcdAMD64Entry btcdAMD64.size)
    (spill : UserSpan p.writable (r 4 + 40) 8)
    (link : UserSpan p.readable (r 4) 8)
    (caller : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (outside : Outside (readLE m (r 4) 8) btcdAMD64Entry btcdAMD64)
    (access : FinalityAccess (UserSpan p.readable) heap)
    (heightRep : ((r 3).truncate 32).toInt = (ctx.height : Int))
    (timeRep : (unixSecondsOfWords (r 1) (r 7)).toInt = (ctx.timeFor clock : Int)) :
    let s : State := ⟨btcdAMD64Entry, r, .unknown, m, fs⟩
    let target := readLE m (r 4) 8
    let out := store64 m (r 4 + 40) (r 6)
    let answer := body.isLockTimeSatisfied clock ctx
    PairedReturn false (callee p target) s (fun t => t.pc = target ∧ Returned r fs out answer t) ∧
      ProcessorReturn s out answer := by
  have executeSpan := callee_span ex outside
  have ret := checked_isLockTimeSatisfied (callee p (readLE m (r 4) 8)) body ctx clock r m fs
    .unknown mapped apart heap executeSpan spill link caller access heightRep timeRep
  obtain ⟨aligned, first⟩ := btcd_aligned (fs := fs) (f := .unknown) mapped apart heap
  have stop : ¬(callee p (readLE m (r 4) 8)).executable (readLE m (r 4) 8) :=
    fun h => h.2 rfl
  have pair := paired_return btcd_covered btcd_rules btcd_closed mapped executeSpan rfl stop
    first aligned (btcd_noCall mapped apart heap) ret
  refine ⟨pair, pair.observe rfl (by simp) ?_⟩
  intro t h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

#assert_axioms btcd_finality

end BtcLean.Impl.ISA.X86.Rattle
