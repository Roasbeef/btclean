import RattleTruncatedEvalRetire
import RattleTruncatedSelected

/-!
  # One processor execution across both Core returns

  The continuation accepts every assignment to the arithmetic
  flags. It therefore accepts the precise result of the earlier
  cycles, including their final memory, registers and flag values.

  Checked claims:
  * No reset or external service separates the thirty interpreter
    cycles from the subsequent twenty-four verifier cycles.
  * Every physical result reports error 15 in the posted slot and
    restores the original caller. Each initialization has a result.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages (coreAMD64EvalScriptBase)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase coreAMD64VerifyScript)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open VerifyWitness (sp)
open Core.SplitScript (src)
open _root_.X86.Decode (Dialect)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {m : Memory} {data : Word} {sig : List UInt8}
  {entry test failed guard out : State}

/-- The reader has returned false to EvalScript at +533. Its checked
return to VerifyScript and the ensuing checked return to the public
caller share the state reached after writing the error. -/
def TruncatedEvalRun (flags : Script.Flags) (m : Memory) (data : Word) (sig : List UInt8)
    (entry test failed guard out : State) : Prop :=
  (CheckedTrace permissions ⟨coreAMD64VerifyScriptBase, flagRegisters flags, .unknown, m, 0x6000⟩
    entry ∧ UnlockingCall coreAMD64VerifyScriptBase sp 0x6000 0xc0ffee (flagRegisters flags)
    m entry ∧ Eval.Truncated.Path permissions coreAMD64EvalScriptBase sp 0x6000
    (flagRegisters flags 9) (coreAMD64VerifyScriptBase + 324) data sig entry failed ∧
    Mapped coreAMD64VerifyScriptBase (region coreAMD64VerifyScript 0 873) failed.mem) ∧
  CheckedTrace permissions entry test ∧
  Eval.Truncated.ReadFailure permissions entry.mem coreAMD64EvalScriptBase sp 0x6000
    (flagRegisters flags 9) (coreAMD64VerifyScriptBase + 324) data entry.regs sig test ∧
  Returns permissions test (· = failed) ∧
  Runs true { test with flags := .unknown } failed 30 ∧
  failed.mem = storeLE 4 test.mem (flagRegisters flags 9) 15 ∧
  TruncatedRetired flags failed guard out

/-- With the split-script address, the reached reader and interpreter
also give the original verifier continuation at +324. -/
theorem TruncatedEvalRun.reached
    (h : TruncatedEvalRun flags m src sig entry test failed guard out) :
    ReachedTruncation flags m sig entry failed := h.1

private theorem accept_flags {s t : State} {n : Nat}
    (h : Runs true { s with flags := .unknown } t n) : Runs true s t n := by
  intro d bias initial q ram cpu page input
  obtain ⟨bytes, ctl, quiet, pc, regs, _, thread⟩ := input
  exact h cpu page ⟨bytes, ctl, quiet, pc, regs, unknown_flags _, thread⟩

/-- The reader failure admits one uninterrupted 54-cycle execution
through both guard loads, restores and returns. -/
theorem TruncatedEvalRun.runs (h : TruncatedEvalRun flags m data sig entry test failed guard out) :
    Runs true { test with flags := .unknown } out 54 := by
  obtain ⟨_, _, _, _, first, _, last⟩ := h
  exact first.append (accept_flags last.checked.2)

/-- Every completion starting at the failed reader test gives the same
physical error and public caller observations. The final bytes are
those reached by the four-byte write inside the interpreter. -/
def TruncatedEvalCycles (flags : Script.Flags) (test failed out : State) : Prop :=
  ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
    ∀ f : _root_.X86.Flags,
      let post := VerifyObserved flags false 15 failed out bias
      RamRun bias post (ramImage bias test.mem) (cycles d.cpu 54 (entryRegs test f)) ∧
        ∃ ram q, post ram q

/-- The actual failure test supports both processors and every aligned
physical placement. All results agree with the checked caller on its
false result, restored registers, thread base and status word. -/
theorem TruncatedEvalRun.observe (h : TruncatedEvalRun flags m data sig entry test failed guard out)
    (status : (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = 15) :
    TruncatedEvalCycles flags test failed out := by
  have executed : Runs true { test with flags := .unknown } out 54 := h.runs
  obtain ⟨_, _, ⟨site, tls, _⟩, _, _, _, retired⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, pc, fs, restored, value, same⟩ := retired
  obtain ⟨top, bx, bp, r12, r13, r14, r15⟩ := restored
  intro d bias cpu page f
  have concrete := realizes_entry (tls := true) { test with flags := .unknown } bias f rfl
    (by change test.pc.toNat < _; rw [site]; decide)
    (by intro _; change test.fsBase.toNat < _; rw [tls]; decide)
  have observed : RamRun bias (VerifyObserved flags false 15 failed out bias)
      (ramImage bias test.mem) (cycles d.cpu 54 (entryRegs test f)) := by
    apply (executed cpu page concrete).mono
    intro ram q result
    obtain ⟨bytes, _, _, rip, regs, _, thread⟩ := result
    have answer := (regs .rax (by decide)).trans value
    have word := (bytes.statusWord flags).trans status
    exact ⟨rip.trans pc, (thread rfl).1.trans fs, (regs .rsp (by decide)).trans top,
      (regs .rbx (by decide)).trans bx, (regs .rbp (by decide)).trans bp,
      (regs .r12 (by decide)).trans r12, (regs .r13 (by decide)).trans r13,
      (regs .r14 (by decide)).trans r14, (regs .r15 (by decide)).trans r15,
      answer, word, by rw [answer]; decide, by rw [word]; decide, regs, same ▸ bytes⟩
  exact ⟨observed, observed.result⟩

#assert_axioms TruncatedEvalRun
#assert_axioms TruncatedEvalRun.reached
#assert_axioms TruncatedEvalRun.runs
#assert_axioms TruncatedEvalCycles
#assert_axioms TruncatedEvalRun.observe

end BtcLean.Impl.ISA.X86.Rattle
