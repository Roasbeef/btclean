import SailTrace
import BtcLean.Impl.ISA.RV64.Finality
import BtcLean.Impl.ISA.RV64.CoreFinality

/-!
  # Finality returns in lockstep with RV64 Sail

  Restrict only the executable bytes for these two leaf functions. This
  gives a finite set of halfword-aligned PCs, including the high half of
  each 32-bit instruction. Check the effects even at these extra offsets
  whenever the local decoder succeeds. The separate linear scan still
  requires exact operation and width agreement at every instruction.

  Checked claims:
  * Each permission-checked step inside a finality image retires in Sail
    with the same PC, register file and shared memory.
  * All three RV64 layouts return the Lean lock-time result after a finite
    trace of these paired steps, including the return instruction.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV BtcLean.Impl.ISA.FinalityImages

set_option maxRecDepth 32768 in
private theorem btcd_fetches : everyHalfword btcdRV64 0 81 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem core_fetches : everyHalfword coreRV64 0 57 = true := by decide +kernel

open BtcLean.Impl.Btcd

/-- For each represented Go call the finality verdict, live registers and
exact spill agree with the specification on a finite trace of paired steps. -/
def PairedFinalityAt (addr : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (p : Permissions) (body : TxBody) (ctx : TxContext) (clock : LockTimeClock)
    (r : Nat → Word) (m : Memory),
    UserRAM p → Text.Mapped addr code m → Apart (r 2 + 40) addr code.size →
    ∀ heap : Heap m (r 2 + 40) (r 10) body.lockTime.toBitVec
      (body.inputs.val.map (·.sequence.toBitVec)),
    TextAccess p addr code.size → Span p.writable (r 2 + 40) 8 →
    FinalityAccess (DataAccess p.readable) heap → r 1 &&& ~~~1 = r 1 →
    ((r 11).truncate 32).toInt = (ctx.height : Int) →
    (unixSecondsOfWords (r 12) (r 13)).toInt = (ctx.timeFor clock : Int) →
    PairedReturn p addr code ⟨addr, r, m⟩ (Returned r (store64 m (r 2 + 40) (r 14))
      (body.isLockTimeSatisfied clock ctx))

private theorem paired_btcd {addr : Word} (proved : CheckedFinalityAt addr btcdRV64) :
    PairedFinalityAt addr btcdRV64 := by
  intro p body ctx clock r m ramOK mapped apart heap ex spill access ra ht tm
  exact paired_return btcd_fetches ramOK ex mapped
    (proved (withinText p addr btcdRV64.size) body ctx clock r m mapped apart heap
      (restricted ex) spill access ra ht tm)

/-- Sail and the local machine agree from entry through the return on
the original release and fork layouts of the linked Go finality code. -/
theorem paired_both_layouts :
    PairedFinalityAt entry image ∧ PairedFinalityAt btcdRV64Entry btcdRV64 := by
  obtain ⟨release, fork⟩ := checked_both_layouts
  rw [← same_finality_bytes.1] at release ⊢
  exact ⟨paired_btcd release, paired_btcd fork⟩

/-- The pinned RV64 Core finality helper returns the lock-time verdict
through paired steps, restoring the stack pointer and link, preserving
the specified registers and making exactly the two stack stores. -/
theorem paired_isFinalTx (p : Permissions) (bias : Word)
    (body : TxBody) (ctx : TxContext)
    (clock : LockTimeClock) (r : Nat → Word) (m : Memory) (height : BitVec 32)
    (ramOK : UserRAM p)
    (mapped : Text.Mapped (bias + coreRV64Entry) coreRV64 m)
    (apart : DisjointRead (r 2 + (-32)) 32 (bias + coreRV64Entry) coreRV64.size)
    (guard : DisjointRead (r 2 + (-32)) 32
      (CoreFinality.guardAddress (bias + coreRV64Entry) m) 8)
    (heap : Core.Heap m (r 2 + (-32)) 32 (r 10) body.lockTime.toBitVec
      (body.inputs.val.map (·.sequence.toBitVec)))
    (ra : r 1 &&& ~~~1 = r 1) (abi : r 11 = BitVec.ofInt 64 height.toInt)
    (access : CoreFinality.Access p (bias + coreRV64Entry) r m
      (body.inputs.val.map (·.sequence.toBitVec)))
    (heightRep : height.toInt = (ctx.height : Int))
    (timeRep : (r 12).toInt = (ctx.timeFor clock : Int)) :
    PairedReturn p (bias + coreRV64Entry) coreRV64 ⟨bias + coreRV64Entry, r, m⟩
      (CoreFinality.Returned r (CoreFinality.stores (bias + coreRV64Entry) r m)
        (body.isLockTimeSatisfied clock ctx)) := by
  obtain ⟨slot, rd, save, restore, spill, check, tx, ex⟩ := access
  apply paired_return core_fetches ramOK ex mapped
  exact CoreFinality.checked_isFinalTx _ bias body ctx clock r m height mapped apart guard
    heap ra abi ⟨slot, rd, save, restore, spill, check, tx, restricted ex⟩ heightRep timeRep

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_both_layouts
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_isFinalTx

end BtcLean.Impl.ISA.RV64.SailCheck
