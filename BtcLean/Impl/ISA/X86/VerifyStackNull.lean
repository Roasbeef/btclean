import BtcLean.Impl.ISA.X86.VerifyStackFinish
import BtcLean.Impl.ISA.X86.VerifyPairRelease

/-!
  # Releasing a stack ending in a null vector on x86-64

  A false result adds an occupied header without a payload
  allocation. The destructor tests the pointer before reaching
  the sized delete call. The null arm skips that call only.

  Checked claims:
  * The checked increment selects either a release or another
    increment with the same stopping address.
  * A final null vector returns to the array cleanup loop and
    the release at full capacity still precedes the checked RET.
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
  {base sp fs canary ret array slot ptr stop address : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {rest : Items} {bytes others : List UInt8}

/-- Incrementing a nonterminal destructor cursor examines the
next header and skips the payload call exactly for a null pointer. -/
theorem Cleanup.advanceSlot (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (pc : s.pc = base + 798) (leave : Leaving sp array stop ok s.regs)
    (cur : s.regs 14 = slot) (more : slot + 24 ≠ stop)
    (read : UserSpan p.readable (slot + 24) 8)
    (value : readLE s.mem (slot + 24) 8 = ptr) :
    CheckedArrives p s fun t =>
      t.pc = (if ptr = 0 then base + 798 else base + 776) ∧ t.fsBase = s.fsBase ∧
      t.mem = s.mem ∧ Leaving sp array stop ok t.regs ∧ t.regs 14 = slot + 24 ∧
      t.regs 7 = ptr := by
  obtain ⟨loc, regs, flags, heap, tls⟩ := s
  dsimp only at pc leave cur env value
  subst loc
  have mapped := env.code.1
  have ex := env.code.2.1
  have last := leave.2.2.2.1
  x86_block mapped
  rw [cur, last, ite_eq_left (by simpa using more)]
  x86_block mapped
  simp only [VectorFrame.zeroAdd, VectorFrame.addZero, value, beq_iff_eq]
  refine ⟨read, ?_, _, .refl, rfl, rfl, rfl, leave, rfl, rfl⟩
  split
  · exact (ex.2 798 (by decide +kernel)).1
  exact (ex.2 776 (by decide +kernel)).1

private theorem beforeArray
    (trace : CheckedTrace p s t) (fs : t.fsBase = s.fsBase) (mem : t.mem = s.mem)
    {call : State} {size : Word} (h : Request p base sp 836 array size t call) :
    Request p base sp 836 array size s call :=
  ⟨trace.trans h.1, by rw [← fs, ← mem]; exact h.2.1, h.2.2⟩

/-- The final null header contributes no delete request. The
checked loop continues from that increment to the full-capacity
array delete and the real caller return. -/
theorem Cleanup.finishNull (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (pc : s.pc = base + 798) (leave : Leaving sp array (slot + 24 + 24) ok s.regs)
    (cur : s.regs 14 = slot) (read : UserSpan p.readable (slot + 24) 8)
    (empty : readLE s.mem (slot + 24) 8 = 0)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + word (24 * capacity))
    (slots : DataAllocation live p array (24 * capacity))
    (runtime : StackReleases p live response base sp array capacity [] s) :
    ∃ back, StackDeleted p live response base sp array capacity [] s back ∧
      Returns p back (fun t => t.pc = ret ∧ t.fsBase = s.fsBase ∧ GetOp.Restored r t.regs ∧
        t.regs 0 = answer ok ∧ Retained live sp s.mem t.mem) := by
  obtain ⟨_, t, path, next, fs, mem, state, cursor, _⟩ :=
    env.advanceSlot pc leave cur (by simp) read empty
  have step : ∀ call, Request p base sp 836 array (word (24 * capacity)) t call →
      Request p base sp 836 array (word (24 * capacity)) s call := by
    intro call req
    exact beforeArray path fs mem req
  have replies : StackReleases p live response base sp array capacity [] t := by
    rw [StackReleases] at runtime ⊢
    exact fun free call req => runtime free call (step call req)
  obtain ⟨back, deleted, result⟩ :=
    finishStackArray (s := t) (by rw [fs, mem]; exact env) next state cursor
      (by rw [mem]; exact limit) slots replies
  rw [StackDeleted] at deleted
  obtain ⟨call, request, reply⟩ := deleted
  refine ⟨back, ?_, by rw [fs, mem] at result; exact result⟩
  rw [StackDeleted]
  exact ⟨call, step call request, reply⟩

end BtcLean.Impl.ISA.X86.Verify
