import BtcLean.Impl.ISA.RV64.EvalDupZeroKeyGrown
import BtcLean.Impl.ISA.RV64.EvalInitialDupDelete

/-!
  # Returning to OP_DUP with an additional null item

  Growing a full stack requires one array allocation and one sized
  deletion of the old array. The empty source needs neither operation.

  Checked claims:
  * The helper returns to the checked null test on the temporary.
  * The handler continues to the depth test with the enlarged stack.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open Payload.Sequence (Context Incoming)
open StackItems (withItems)
open StackCopy (beforeMove)
open VerifySequencePool (permissions respond)
open SequencePool (headers)

set_option maxRecDepth 65536

variable {sp slot : Word} {r : Nat → Word} {m : Memory} {live : Word → Prop}
  {fn : Word} {t : State} {data stop guard canary : Word}
  {items : StackItems.Items} {program : List UInt8} {next : Word}

/-- Given the existing service for a doubled array, the checked call
and the null test return the new stack at the common depth test. -/
theorem EmptyVectorCall.insert
    (ctx : Context permissions live m r 0 fn sp guard canary data stop program)
    (h : EmptyVectorCall permissions live coreRV64EvalScriptBase sp guard canary stop
      slot r m t items next)
    (alloc : StackCopy.GrowRuntime permissions (beforeMove (withItems live items)
      slot items.length) respond (coreRV64EvalScriptBase + -0x4b752) (sp + -112) items.length t) :
    let base := coreRV64EvalScriptBase
    let dest := headers (2 * items.length)
    ∃ u v, StackCopy.NullGrowth permissions (withItems live items) respond
      (base + -0x4b752) (sp + -112) slot dest items.length t u ∧
      CheckedTrace permissions u v ∧ v.pc = base + 460 ∧ LoopRegs t.regs v.regs ∧
      Incoming permissions live v.mem r (items ++ [(0, [])]) dest (2 * items.length) ∧
      Eval.Copy.Kept live sp (r 10) t.mem v.mem ∧
      Payload.Sequence.Images permissions live m v.mem := by
  have loc : (⟨coreRV64EvalScriptBase + -0x4b752, t.regs, t.mem⟩ : State) = t := by
    rw [← h.pc]
  have equal : readLE t.mem (t.regs 12 + 8) 8 = readLE t.mem (t.regs 12) 8 := by
    rw [h.source, h.item.1, h.item.2.1]
  obtain ⟨dest, u, calls, slots, grown⟩ :=
    StackCopy.returns_nullGrowth (h.growth ctx) equal (loc.symm ▸ alloc)
      (fun _ _ _ req => ⟨_, VerifySequencePool.atDelete req.2.1, rfl,
        fun _ _ => rfl, fun _ _ => rfl⟩)
  have fixed : dest = headers (2 * items.length) := by
    obtain ⟨_, _, _, ⟨_, via, _⟩, _⟩ := calls
    exact (VerifySequencePool.largerAddress via h.limit).1
  subst dest
  change StackCopy.NullGrowth _ _ _ _ _ _ _ _
    ⟨coreRV64EvalScriptBase + -0x4b752, t.regs, t.mem⟩ _ at calls
  rw [loc] at calls
  obtain ⟨incoming, head, keep⟩ := h.stored ctx slots grown
  have held : LoopRegs t.regs u.regs := by
    intro j hj
    obtain ⟨_, top, gp, tp, _, stack, obj, err, _, st, ver, index, flag, _, _, stop⟩ := grown.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
  have images : Payload.Sequence.Images permissions live m u.mem :=
    fun image ex span => calls.mapped (h.images image ex span) ex (StackItems.prior _ span)
  have prog := ctx.prog.ready
  have image := images prog.text prog.exec ctx.copy.reserved.image
  have stack := h.regs.1
  rw [← stack] at head
  obtain ⟨v, run, pc, regs, same⟩ :=
    resumeNull image prog.exec (stack.symm ▸ ctx.prog.access) (stack.symm ▸ ctx.prog.aligned)
      held head.1
  have site : u.pc = coreRV64EvalScriptBase + 4752 := grown.1.trans h.link
  change CheckedTrace permissions ⟨coreRV64EvalScriptBase + 4752, _, _⟩ _ at run
  rw [← site] at run
  exact ⟨u, v, calls, run, pc, regs, same.symm ▸ incoming, same.symm ▸ keep,
    same.symm ▸ images⟩

end BtcLean.Impl.ISA.RV64.Eval.Dup
