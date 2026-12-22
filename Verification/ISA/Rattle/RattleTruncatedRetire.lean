import RattleTruncatedBranch
import RattleVerifyObserved

/-!
  # The x86-64 verifier's failed unlocking return in Rattle

  Both parts of the processor run share the same registers, flags
  and RAM at the guard load. The earlier branch needs no delete
  response. The existing return proof takes the actual flags left
  by the null-pointer test.

  Checked claims:
  * The failed first interpreter call reaches the same guard and
    restored public caller in the linked trace and both processor models.
  * Twenty-four consecutive cycles return zero while preserving memory.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {s guard out : State}

/-- Twelve cycles reach the guard and twelve more execute through
RET. The intervening state belongs to the same checked return. -/
def TruncatedRetired (flags : Script.Flags) (s guard out : State) : Prop :=
  s.pc = coreAMD64VerifyScriptBase + 324 ∧ s.fsBase = 0x6000 ∧
  CheckedTrace permissions s guard ∧ guard.pc = coreAMD64VerifyScriptBase + 836 ∧
  guard.fsBase = 0x6000 ∧ guard.regs 5 = sp + 2624 ∧ guard.regs 12 = 0 ∧
  guard.mem = s.mem ∧ Returns permissions guard (· = out) ∧
  Runs true { s with flags := .unknown } guard 12 ∧ Runs true guard out 12 ∧
  out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) out.regs ∧
  out.regs 0 = 0 ∧ out.mem = s.mem

/-- The joint execution gives the linked verifier's checked early
exit and one uninterrupted 24-cycle processor execution. -/
theorem TruncatedRetired.checked (h : TruncatedRetired flags s guard out) :
    Truncated.Exit permissions coreAMD64VerifyScriptBase sp 0x6000 0x5000
      (flagRegisters flags) s out ∧ Runs true { s with flags := .unknown } out 24 := by
  obtain ⟨_, _, path, pc, seg, bp, no, mem, ret, steps, cycles, done⟩ := h
  obtain ⟨last, _, trace, retOp, step, rfl⟩ := ret
  exact ⟨⟨guard, last, path, pc, seg, bp, no, mem, trace, retOp, step, done⟩,
    steps.append cycles⟩

/-- From the reached failed return with its untouched header and
saved slots, Rattle and the checked verifier restore the same caller. -/
theorem truncated_retire (mapped : Mapped coreAMD64VerifyScriptBase part s.mem)
    (access : UserSpan permissions.readable sp 2632)
    (tls : UserSpan permissions.readable ((0x6000 : Word) + 40) 8)
    (value : readLE s.mem (0x6000 + 40) 8 = 0xc0ffee)
    (link : Link permissions s.mem sp (flagRegisters flags 9) 0x5000)
    (saved : Saved s.mem sp 0xc0ffee (flagRegisters flags))
    (pc : s.pc = coreAMD64VerifyScriptBase + 324) (thread : s.fsBase = 0x6000)
    (top : s.regs 4 = sp + 1856) (bp : s.regs 5 = sp + 2624) (no : s.regs 0 = 0)
    (empty : Stacks sp s.mem) (ex : UserSpan permissions.executable
      coreAMD64VerifyScriptBase part.size) :
    ∃ guard out, TruncatedRetired flags s guard out := by
  have run := truncated_branch (fs := 0x6000) (f := s.flags) mapped access (by decide)
    top bp no empty.2.1 empty.2.2.1 ex
  have caller : (⟨coreAMD64VerifyScriptBase + 324, s.regs, s.flags, s.mem, 0x6000⟩ : State) =
      s := by rw [← pc, ← thread]
  have unknown : (⟨coreAMD64VerifyScriptBase + 324, s.regs, .unknown, s.mem, 0x6000⟩ : State) =
      { s with flags := .unknown } := by rw [← pc, ← thread]
  rw [caller, unknown] at run
  obtain ⟨guard, path, branch, site, fs, fp, zero, mem⟩ := run
  have result := verify_retire (f := guard.flags) mapped access (by decide) tls (by decide)
    value rfl link saved fp ex
  have entry : (⟨coreAMD64VerifyScriptBase + 836, guard.regs, guard.flags, s.mem, 0x6000⟩ :
      State) = guard := by rw [← site, ← mem, ← fs]
  rw [entry, zero] at result
  obtain ⟨_, _, out, checked, cycles, rfl, done⟩ := result
  exact ⟨guard, out, pc, thread, path, site, fs, fp, zero, mem, checked, branch, cycles, done⟩

#assert_axioms TruncatedRetired
#assert_axioms TruncatedRetired.checked
#assert_axioms truncated_retire

end BtcLean.Impl.ISA.X86.Rattle
