import BtcLean.Impl.ISA.LoopNext
import BtcLean.Impl.ISA.RV64.LoopFrame

/-!
  # The loop has returned on RV64

  This module only has the statement. The list of ranges that may have changed is a
  parameter, because the witness script can go to a row behind the last script.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop

/-- The loop returned to its caller. The result is nil if and only if `good` holds. The
memory was `m` at the start, and only the ranges `rs` have changed. -/
structure Over (j : Job) (w : Turn) (link : Word) (rs : List (Word × Nat)) (good : Prop)
    (m : Memory) (t : State) : Prop where
  /-- The return address. -/
  pc : t.pc = link &&& ~~~1
  /-- The stack pointer. -/
  stack : t.regs 2 = w.a.sp + 24
  /-- The goroutine. -/
  thread : t.regs 27 = w.g
  /-- The verdict. -/
  verdict : t.regs 10 = 0 ↔ good
  /-- The changes. -/
  spent : ∃ cost, GoSpent j.H w.a.sp rs cost m t.mem

variable {j : Job} {w : Turn} {link : Word} {rs qs : List (Word × Nat)} {good : Prop}
  {m heap : Memory} {t : State} {cost : Nat}

/-- The same with the changes before. -/
theorem Over.after (h : Over j w link rs good heap t) (s : GoSpent j.H w.a.sp qs cost m heap)
    (one : ∀ r ∈ rs, r ∈ qs) : Over j w link qs good m t := by
  obtain ⟨_, spent⟩ := h.spent
  exact ⟨h.pc, h.stack, h.thread, h.verdict, _, s.trans (spent.wider one le_rfl)⟩

/-- The same with a longer list of changes and an equivalent verdict. -/
theorem Over.wider {same : Prop} (h : Over j w link rs good m t) (one : ∀ r ∈ rs, r ∈ qs)
    (eq : good ↔ same) : Over j w link qs same m t := by
  obtain ⟨_, spent⟩ := h.spent
  exact ⟨h.pc, h.stack, h.thread, h.verdict.trans eq, _, spent.wider one le_rfl⟩

end BtcLean.Impl.ISA.RV64.Loop
