import BtcLean.Impl.ISA.X86.VerifyStackDelete

/-!
  # The x86-64 stack destructor loop

  Each iteration protects the remaining payloads. The end cursor
  counts occupied slots. A separate capacity word gives the full
  byte count for the final array delete, including any spare slots.

  Checked claims:
  * The checked exit frees the whole allocation and restores the caller.
  * Every nonempty suffix can run to that return, preserving the verdict.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m out : Memory}
  {base sp fs canary ret array slot ptr : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {rest : Items} {bytes : List UInt8}

/-- At the end of the occupied prefix the checked exit reads the
capacity, calls sized delete once for the array and executes RET.
The saved result and all protected reads outside the spills survive. -/
theorem finishStackArray (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (pc : s.pc = base + 798) (leave : Leaving sp array (slot + 24) ok s.regs)
    (cur : s.regs 14 = slot)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + word (24 * capacity))
    (slots : DataAllocation live p array (24 * capacity))
    (runtime : StackReleases p live response base sp array capacity [] s) :
    ∃ back, StackDeleted p live response base sp array capacity [] s back ∧
      Returns p back (fun t => t.pc = ret ∧ t.fsBase = s.fsBase ∧ GetOp.Restored r t.regs ∧
        t.regs 0 = answer ok ∧ Retained live sp s.mem t.mem) := by
  obtain ⟨loc, regs, flags, heap, tls⟩ := s
  dsimp only at pc leave cur limit
  subst loc
  rw [StackReleases] at runtime
  obtain ⟨_, _, path, args, bp, result⟩ :=
    dropArray (f := flags) (fs := tls) env.code.1 env.access env.write leave
      (by rw [cur]) slots.1.1 limit env.target env.code.2.1
  obtain ⟨back, call, returned⟩ := Cleanup.finishArray
    (s := ⟨base + 798, regs, flags, heap, tls⟩) env
    (m := heap) (fun _ _ _ _ => rfl) path args bp result slots.1.1 (runtime slots.1.2.2)
  exact ⟨back, by rw [StackDeleted]; exact call, returned⟩

/-- The linked loop deletes all remaining payloads in order, then
the array, and reaches the actual caller with the saved verdict. -/
theorem Pending.finish (h : Pending p (withRegion live array (24 * capacity)) sp s.mem
      slot ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + word (24 * capacity))
    (slots : DataAllocation live p array (24 * capacity))
    (path : CheckedArrives p s (SelectedPayload base sp s.fsBase array
      (stackEnd slot ((ptr, bytes) :: rest)) slot ptr ok s.mem))
    (runtime : StackReleases p live response base sp array capacity ((ptr, bytes) :: rest) s) :
    ∃ back, StackDeleted p live response base sp array capacity ((ptr, bytes) :: rest) s back ∧
      Returns p back (fun t => t.pc = ret ∧ t.fsBase = s.fsBase ∧ GetOp.Restored r t.regs ∧
        t.regs 0 = answer ok ∧ Retained live sp s.mem t.mem) := by
  induction rest generalizing slot ptr bytes s with
  | nil =>
    obtain ⟨t, drop, pc, tls, leave, cur, next, kept, _, release⟩ := h.release env path runtime
    have cap := (kept.slot env.frame 2000#64 (by decide) (by decide)).trans limit
    have done : Leaving sp array (slot + 24) ok t.regs := by
      simpa [stackEnd, word] using leave
    obtain ⟨back, tail, before, out, trace, stop, step, link, thread, restore, result, same⟩ :=
      finishStackArray next pc done cur cap slots release
    refine ⟨back, ?_, before, out, trace, stop, step, link, thread.trans tls, restore, result,
      fun a n span gap => (same a n span gap).trans (kept a n span gap)⟩
    rw [StackDeleted]
    exact ⟨t, drop, tail⟩
  | cons item rest ih =>
    obtain ⟨address, data⟩ := item
    obtain ⟨t, drop, pc, tls, leave, cur, next, kept, suffix, release⟩ :=
      h.release env path runtime
    have cap := (kept.slot env.frame 2000#64 (by decide) (by decide)).trans limit
    have selected := suffix.advance next pc leave cur
    obtain ⟨back, tail, before, out, trace, stop, step, link, thread, restore, result, same⟩ :=
      ih suffix next cap selected release
    refine ⟨back, ?_, before, out, trace, stop, step, link, thread.trans tls, restore, result,
      fun a n span gap => (same a n span gap).trans (kept a n span gap)⟩
    rw [StackDeleted]
    exact ⟨t, drop, tail⟩

end BtcLean.Impl.ISA.X86.Verify
