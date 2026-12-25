import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreThrowArea
import BtcLean.Impl.ISA.RV64.CoreThrowTextCode
import BtcLean.Impl.ISA.RV64.CoreVectorStorage

/-!
  # The release of the text on RV64

  Checked claims:
  * `disposeText`: a string with a text of 22 bytes releases its block with a
    jump to the sized delete.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (StackReads.foreign)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell q back buf guard : Word} {mine news : List (Word × Nat)} {k : Nat}
  {r g : Nat → Word} {u : State} {post : State → Prop}

/-- The table entry of the stack guard, relative to the function. -/
private theorem disposeGuard : coreRV64StringDisposeBase + 13057222#64 = guardSlot := by decide

/-- The function ends with a jump to the sized delete. -/
private theorem disposeCode (code : ThrowLinked p m) (room : ThrowRoom p q)
    (seen : ThrowGuard p m q cell guard) (top : r 2 = q) (link : r 1 = back)
    (at_ : r 10 = q + 8#64) (first : readLE m (q + 8#64) 8 = buf)
    (size : readLE m (q + 24#64) 8 = 22) (own : buf ≠ q + 24#64) :
    CheckedArrives p ⟨coreRV64StringDisposeBase, r, m⟩ (fun t =>
      t.pc = HeapService.delete.base ∧ t.regs 1 = back ∧ t.regs 2 = q ∧ t.regs 10 = buf ∧
      t.regs 11 = word 23 ∧ (∀ j ∈ saved, t.regs j = r j) ∧
      Changes (spots q [(18446744073709551584#64, 32)]) m t.mem) := by
  have linked := (code .dispose).1
  have ex := (code .dispose).2
  simp only [ThrowCode.base, ThrowCode.image] at linked ex
  rw [show coreRV64StringDisposeBase = coreRV64StringDisposeBase + 0 by decide]
  have far : (buf == q + 24#64) = false := beq_eq_false_iff_ne.mpr own
  have g1 := seen.slotRead
  have g2 := seen.read
  rv_steps 5 linked ex room [top, link, at_, disposeGuard, seen.slot, seen.value, first, size,
    StackReads.foreign seen.slotGap, StackReads.foreign seen.gap, far, bne, beq_self_eq_true]
  exact ⟨_, .refl, by dsimp only [HeapService.base]; decide, rfl, rfl, rfl, rfl,
    by simp [saved, put_apply], by rv_spots⟩

/-- The stack below the caller. -/
def belowSlots : List (Word × Nat) := [(18446744073709535232#64, 16384)]

/-- The block of the text is released. -/
theorem disposeText (code : ThrowLinked p base) (ses : Session p H lib S base cell)
    (frame : StackFrame S 16384 80 q) (call : Calling q g m coreRV64StringDisposeBase back u)
    (even : back.toNat % 2 = 0) (at_ : u.regs 10 = q + 8#64)
    (first : readLE u.mem (q + 8#64) 8 = buf) (size : readLE u.mem (q + 24#64) 8 = 22)
    (work : HeapWork H S base u.mem ((buf, 23) :: mine) k)
    (trail : HeapTrail H (spots q [(18446744073709535232#64, 16464)]) start u.mem news)
    (known : (buf, 23) ∈ news)
    (next : ∀ v, CallSite q g back v → H.Keeps ((buf, 23) :: spots q belowSlots) u.mem v.mem →
      HeapWork H S base v.mem mine k →
      HeapTrail H (spots q [(18446744073709535232#64, 16464)]) start v.mem news →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨pc, r, m0⟩ := u
  obtain ⟨rfl, -, link, top, kept⟩ := call
  dsimp only at *
  have away := work.away _ List.mem_cons_self
  have own : buf ≠ q + 24#64 := by
    rintro rfl
    exact away _ (hits_offset (a := q + 24#64) (i := 0) (by decide : 0 < 23))
      ((frame.slot 24#64 23 (by decide)) _ (hits_offset (by decide : 0 < 23)))
  obtain ⟨t, path, pc, link1, top1, arg, count, same, keep⟩ := disposeCode (code.work ses work)
    (frame.room ses) (frame.seen ses work) top link at_ first size own
  obtain ⟨work1, trail1⟩ := frame.stored work trail keep (by decide) (by decide)
  refine .code path (destroyBlock ses frame (by decide)
    ⟨pc, rfl, link1, top1, fun j mem => (same j mem).trans (kept j mem)⟩ even work1 (by decide)
    trail1 ⟨_, List.mem_singleton_self _, .offsets (by decide)⟩
    ⟨_, List.mem_append_right _ known, .refl⟩ arg count fun v site keep2 work2 trail2 =>
      next v site ?_ work2 trail2)
  refine Heap.Keeps.trans ((Heap.Keeps.changes keep (frame.owned work (by decide))).parts ?_)
    (keep2.parts ?_)
  · exact List.forall_mem_singleton.mpr ⟨(q + 18446744073709535232#64, 16384),
      by simp [spots, belowSlots], .offsets (by decide)⟩
  · exact List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩, List.forall_mem_singleton.mpr
      ⟨(q + 18446744073709535232#64, 16384), by simp [spots, belowSlots], .offsets (by decide)⟩⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
