import RattleReturn
import RattleMemoryCoreAlignment
import RattleCoreCoverage
import BtcLean.Impl.ISA.X86.CoreFinality

/-!
  # The pinned Core finality helper through RET in Rattle

  The guard at FS plus 40 is copied into the frame and checked again
  at the epilogue. Disjointness and the checked prefix rule exclude
  the call to the stack-protector failure handler. The proof works at
  any load bias satisfying the image and memory hypotheses.

  Checked claims:
  * The concrete processor cycles agree with the checked Core path.
  * RIP, RSP, RAX and final user memory satisfy the transaction finality
    specification under both tested CPU configurations.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd BtcLean.Impl.ISA.FinalityImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.Btcd.RiscV (readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.X86.CoreFinality (Access stores)

/-- The relocated Core function returns the specified finality word.
It reaches the saved caller through RET, keeps the guard intact and
never dispatches the direct call to the failure handler. -/
theorem core_finality (p : Permissions) (bias : Word)
    (body : TxBody) (ctx : TxContext)
    (clock : LockTimeClock) (r : Nat → Word) (m : Memory) (fs : Word)
    (mapped : Mapped (bias + coreAMD64Entry) coreAMD64 m)
    (apart : DisjointRead (r 4 - 24) 24 (bias + coreAMD64Entry) coreAMD64.size)
    (guard : DisjointRead (r 4 - 24) 24 (fs + 40) 8)
    (heap : Core.Heap m (r 4 - 24) 24 (r 7) body.lockTime.toBitVec
      (body.inputs.val.map (·.sequence.toBitVec)))
    (access : Access p (bias + coreAMD64Entry) r m fs
      (body.inputs.val.map (·.sequence.toBitVec)))
    (outside : Outside (readLE m (r 4) 8) (bias + coreAMD64Entry) coreAMD64)
    (stack : (r 4).toNat % 8 = 0) (tls : fs.toNat % 8 = 0)
    (user : fs.toNat < 2 ^ 47) (tx : (r 7).toNat % 8 = 0)
    (vector : (body.inputs.val.map (·.sequence.toBitVec)) ≠ [] →
      (readLE m (r 7) 8).toNat % 4 = 0)
    (heightRep : ((r 6).truncate 32).toInt = (ctx.height : Int))
    (timeRep : (r 2).toInt = (ctx.timeFor clock : Int)) :
    let s : State := ⟨bias + coreAMD64Entry, r, .unknown, m, fs⟩
    let target := readLE m (r 4) 8
    let out := stores r m fs
    let answer := body.isLockTimeSatisfied clock ctx
    PairedReturn true (callee p target) s (CoreFinality.Returned r target fs out answer) ∧
      ProcessorReturn s out answer := by
  have executeSpan := callee_span access.1 outside
  have ret := CoreFinality.checked_isFinalTx (callee p (readLE m (r 4) 8)) bias body ctx clock
    r m fs .unknown mapped apart guard heap ⟨executeSpan, access.2⟩ heightRep timeRep
  obtain ⟨aligned, first⟩ := core_aligned (f := .unknown) mapped apart guard heap stack tls tx vector
  have stop : ¬(callee p (readLE m (r 4) 8)).executable (readLE m (r 4) 8) :=
    fun h => h.2 rfl
  have pair := paired_return (s := ⟨bias + coreAMD64Entry, r, .unknown, m, fs⟩)
    (base := bias + coreAMD64Entry) core_covered core_rules core_closed mapped executeSpan
    rfl stop first aligned (core_noCall mapped apart guard heap stack tls tx vector) ret
  refine ⟨pair, pair.observe rfl (fun _ => user) ?_⟩
  intro t h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

#assert_axioms core_finality

end BtcLean.Impl.ISA.X86.Rattle
