import RattleReturnBlock
import RattleEncodingEntry
import BtcLean.Impl.ISA.X86.VerifyReturn

/-!
  # The Core verifier restores its caller in nine cycles

  The last block selects the low word of R12 before popping
  that register. Its six saved words and the caller address come
  from the same unmodified stack.

  Checked claims:
  * The final nine cycles copy the answer, restore the frame and execute RET.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

set_option maxRecDepth 65536

variable {p : RV64.Permissions} {base fs sp canary ret : Word} {m : Memory}
  {regs r : Nat → Word} {f : Flags}

/-- From the successful guard branch, the mapped verifier returns
the low 32 bits of R12 in RAX. The checked RET and nine Rattle cycles
restore the original stack, saved registers and instruction pointer. -/
theorem verify_pops (mapped : Mapped base Verify.part m)
    (access : UserSpan p.readable sp 2632) (aligned : sp.toNat % 8 = 0)
    (stack : r 4 = sp + 2632) (link : Verify.Link p m sp (r 9) ret)
    (saved : Verify.Saved m sp canary r) (bp : regs 5 = sp + 2624)
    (ex : UserSpan p.executable base Verify.part.size) :
    ReturnSegment p ⟨base + 855, regs, f, m, fs⟩ (fun k t =>
      k = 9 ∧ t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧
      t.regs 0 = ((regs 12).truncate 32).zeroExtend 64 ∧ t.mem = m) := by
  obtain ⟨s5, s15, s14, s13, s12, s3, _⟩ := saved
  have zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a
  rattle_return mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  iterate 6 refine ⟨Spend.xSlot access (by decide), frame_slot aligned (by decide), ?_⟩
  refine ⟨link.1, frame_slot aligned (by decide), ?_⟩
  rw [link.2.2.1]
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte,
    s3, s5, s12, s13, s14, s15, stack, BitVec.add_assoc, BitVec.reduceAdd, and_true]
  exact link.2.2.2

#assert_axioms verify_pops

end BtcLean.Impl.ISA.X86.Rattle
