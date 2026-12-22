import BtcLean.Impl.ISA.X86.VectorFrame
import BtcLean.Impl.ISA.X86.VerifyReturn

/-!
  # The failed unlocking call in x86-64 VerifyScript

  A false return at offset 324 branches directly to the main stack
  header at 736. Its null begin and end pointers skip the element
  loop and array delete, so the interpreter's status survives.

  Checked claims:
  * With an unallocated stack, the failure reaches the guarded return
    at offset 836 with zero in R12 and no memory change.
  * The final RET restores the original caller and reports false.
-/

namespace BtcLean.Impl.ISA.X86.Verify.Truncated

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r regs : Nat → Word}
  {base sp fs canary ret : Word} {s t : State}

/-- A failed first interpreter with a null main stack skips the
second call and both deletes, preserving all of memory. -/
theorem bypass (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632)
    (top : regs 4 = sp + 1856) (bp : regs 5 = sp + 2624) (no : regs 0 = 0)
    (start : readLE m (sp + 1984#64) 8 = 0) (stop : readLE m (sp + 1992#64) 8 = 0)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 324, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 836 ∧ t.fsBase = fs ∧ t.regs 5 = sp + 2624 ∧
      t.regs 12 = 0 ∧ t.mem = m) := by
  x86_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [no, ite_eq_left (by decide)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [stop, start, ite_eq_left (by decide)]
  x86_block mapped
  exact ⟨(ex.2 836 (by decide +kernel)).1, _, .refl, rfl, rfl, bp, rfl, rfl⟩

/-- The failure path includes the guard check at 836 and a checked
RET. The final state reuses the interpreter's memory unchanged. -/
def Exit (p : Permissions) (base sp fs ret : Word) (r : Nat → Word) (s t : State) : Prop :=
  ∃ back last, CheckedTrace p s back ∧ back.pc = base + 836 ∧ back.fsBase = fs ∧
    back.regs 5 = sp + 2624 ∧ back.regs 12 = 0 ∧ back.mem = s.mem ∧
    CheckedTrace p back last ∧ firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧
    CheckedStep p last t ∧ t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧
    t.regs 0 = 0 ∧ t.mem = s.mem

/-- The failed unlocking call returns false to the original verifier
caller through the restored guard, registers and return address. -/
theorem finish (mapped : Mapped base part s.mem)
    (access : UserSpan p.readable sp 2632) (tls : UserSpan p.readable (fs + 40) 8)
    (value : readLE s.mem (fs + 40) 8 = canary)
    (stack : r 4 = sp + 2632) (link : Link p s.mem sp (r 9) ret)
    (saved : Saved s.mem sp canary r) (pc : s.pc = base + 324) (thread : s.fsBase = fs)
    (top : s.regs 4 = sp + 1856) (bp : s.regs 5 = sp + 2624) (no : s.regs 0 = 0)
    (empty : Stacks sp s.mem) (ex : UserSpan p.executable base part.size) :
    ∃ t, Exit p base sp fs ret r s t := by
  have run := bypass (fs := fs) (f := s.flags) mapped access top bp no
    empty.2.1 empty.2.2.1 ex
  have caller : (⟨base + 324, s.regs, s.flags, s.mem, fs⟩ : State) = s := by rw [← pc, ← thread]
  rw [caller] at run
  obtain ⟨_, back, path, site, seg, fp, zero, mem⟩ := run
  have done := retire (f := back.flags) mapped access tls value stack link saved fp ex
  have guard : (⟨base + 836, back.regs, back.flags, s.mem, fs⟩ : State) = back := by
    rw [← site, ← mem, ← seg]
  rw [guard, zero] at done
  obtain ⟨last, out, trace, retOp, step, result⟩ := done
  exact ⟨out, back, last, path, site, seg, fp, zero, mem, trace, retOp, step, result⟩

end BtcLean.Impl.ISA.X86.Verify.Truncated
