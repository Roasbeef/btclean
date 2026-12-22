import RattleTruncatedRetire

/-!
  # The physical result of the failed unlocking return

  Use the reached interpreter return as the processor entry. The
  incoming flags are arbitrary. There is no service response or
  reinitialization between the branch and the final RET.

  Checked claims:
  * Every completion restores the caller and reads 15 in physical RAM.
  * Both tested processors have a completion at each page-aligned bias.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (readLE)
open Verify.SequencePool.KeyHash (flagRegisters)
open _root_.X86.Decode (Dialect)

set_option maxRecDepth 65536

/-- All 24 cycles from the original failed unlocking return preserve
the same RAM and end with the caller's false verdict and error 15. -/
def TruncatedCycles (flags : Script.Flags) (s out : State) : Prop :=
  ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
    ∀ f : _root_.X86.Flags,
      let post := VerifyObserved flags false 15 s out bias
      RamRun bias post (ramImage bias s.mem) (cycles d.cpu 24 (entryRegs s f)) ∧
        ∃ ram q, post ram q

/-- The measured run gives both the physical observations on every
completion and an actual completion for each processor initialization. -/
theorem TruncatedRetired.observe {flags : Script.Flags} {s guard out : State}
    (run : TruncatedRetired flags s guard out)
    (status : (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = 15) :
    TruncatedCycles flags s out := by
  have executed : Runs true { s with flags := .unknown } out 24 := run.checked.2
  obtain ⟨site, tls, _, _, _, _, _, _, _, _, _, pc, fs, restored, value, same⟩ := run
  obtain ⟨top, bx, bp, r12, r13, r14, r15⟩ := restored
  intro d bias cpu page f
  have concrete := realizes_entry (tls := true) { s with flags := .unknown } bias f rfl
    (by change s.pc.toNat < _; rw [site]; decide)
    (by intro _; change s.fsBase.toNat < _; rw [tls]; decide)
  have observed : RamRun bias (VerifyObserved flags false 15 s out bias)
      (ramImage bias s.mem) (cycles d.cpu 24 (entryRegs s f)) := by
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

#assert_axioms TruncatedCycles
#assert_axioms TruncatedRetired.observe

end BtcLean.Impl.ISA.X86.Rattle
