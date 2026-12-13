import BtcLean.Impl.ISA.RV64.VerifyTruth

/-!
  # RV64 VerifyScript cleanup after a failed locking script

  A false interpreter return branches past the stack truth test.
  With both stacks unallocated the verifier skips the destructor
  calls and leaves the original error code alone.

  Checked claims:
  * A failed second EvalScript call reaches the shared guard check
    with false in s5 and unchanged memory.
  * The verifier restores the original caller and returns false.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard canary : Word}

/-- If the locking interpreter returned false with both work stacks
unallocated, the verifier reaches the epilogue without writing memory. -/
theorem failedPk (mapped : Text.Mapped base truthCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (no : regs 10 = 0) (headers : Stacks sp m)
    (ex : TextAccess p base truthCode.size) :
    CheckedArrives p ⟨base + 328, regs, m⟩ (fun t =>
      t.pc = base + 472 ∧ t.mem = m ∧ t.regs 21 = 0 ∧
      t.regs 2 = sp ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧ t.regs 24 = guard) := by
  obtain ⟨top, gp, tp, _, _, _, _, _, key⟩ := live
  obtain ⟨start, finish, _, begin', end', cap⟩ := headers
  rv_block mapped
  rw [no, ite_eq_left (by decide)]
  rv_block mapped
  rw [top, begin', end', cap]
  iterate 3 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rv_block mapped
  rv_block mapped
  rw [top, start, finish, ite_eq_left (by decide)]
  iterate 2 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, top, gp, tp, key⟩

/-- A failed locking interpreter with empty stacks returns false to
the verifier's caller, with the interpreter's status word unchanged. -/
theorem returns_failedPk (mapped : Text.Mapped base truthCode m)
    (code : Text.Mapped base part m) (exec : TextAccess p base part.size)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (live : Live r sp guard regs) (no : regs 10 = 0)
    (headers : Stacks sp m) (saved : Saved m sp canary r)
    (valid : DataAccess p.readable guard 8) (value : readLE m guard 8 = canary)
    (ex : TextAccess p base truthCode.size) :
    Returns p ⟨base + 328, regs, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧ t.mem = m) := by
  obtain ⟨⟨pc, rs, heap⟩, path, dest, same, result, top, gp, tp, key⟩ :=
    failedPk mapped access aligned live no headers ex
  dsimp only at dest same result top gp tp key
  subst pc heap
  apply Returns.prepend path
  have finish := retire code access aligned stack link top gp tp key saved valid value exec
  rw [result] at finish
  exact finish

end BtcLean.Impl.ISA.RV64.Verify
