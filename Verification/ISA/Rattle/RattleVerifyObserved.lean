import RattleVerifyDecision

/-!
  # The caller observes the actual verdict and error word

  The verifier returns the Boolean through RAX and a separate
  status through four bytes in memory. Read both from the
  processor execution on the mapped array.

  Checked claims:
  * The physical four-byte read equals the linked status word.
  * Every recorded completion restores the caller and preserves user bytes.
  * For each initialization the observed postcondition is inhabited.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup

set_option maxRecDepth 65536

variable {flags : Script.Flags} {ok : Bool} {code : Word} {m : Memory} {back out : State}

open _root_.X86.Decode (Dialect)

variable {bias : Nat} {ram : Contents}

/-- The four physical status bytes are the low 32 bits of the word
read at the caller's status pointer in the linked state. -/
theorem Backs.statusWord (h : Backs bias ram m) (flags : Script.Flags) :
    ram.read 32 (List.range' (bias + (flagRegisters flags 9).toNat) 4) =
      (readLE m (flagRegisters flags 9) 4).truncate 32 := by
  have slot : UserSpan permissions.writable (flagRegisters flags 9) 4 :=
    (statusSlot (by decide)).1
  have value := (h.bytes slot).reply (by decide)
  rw [List.length_range'] at value
  exact value

/-- The actual final user registers and physical status word, with
the same byte contents across the full virtual user range. -/
def VerifyObserved (flags : Script.Flags) (ok : Bool) (code : Word)
    (back out : State) (bias : Nat) (ram : Contents) (q : Regs) : Prop :=
  q.rip = 0x5000 ∧ q.fs.base = 0x6000 ∧
  q.gpr.get .rsp = flagRegisters flags 4 + 8 ∧
  q.gpr.get .rbx = flagRegisters flags 3 ∧ q.gpr.get .rbp = flagRegisters flags 5 ∧
  q.gpr.get .r12 = flagRegisters flags 12 ∧ q.gpr.get .r13 = flagRegisters flags 13 ∧
  q.gpr.get .r14 = flagRegisters flags 14 ∧ q.gpr.get .r15 = flagRegisters flags 15 ∧
  q.gpr.get .rax = Verify.answer ok ∧
  ram.read 32 (List.range' (bias + (flagRegisters flags 9).toNat) 4) = code.truncate 32 ∧
  (q.gpr.get .rax == 1) = ok ∧
  (ram.read 32 (List.range' (bias + (flagRegisters flags 9).toNat) 4) == 0) = ok ∧
  SameGprs out q ∧ Backs bias ram back.mem

/-- Every initial arithmetic flag setting, both tested CPU configurations
and every page-aligned physical offset give the same public observations.
Each execution has at least one completion. -/
def VerifyCycles (flags : Script.Flags) (ok : Bool) (code : Word) (back out : State) : Prop :=
  ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
    ∀ f : _root_.X86.Flags,
      let post := VerifyObserved flags ok code back out bias
      RamRun bias post (ramImage bias back.mem) (cycles d.cpu 12 (entryRegs back f)) ∧
        ∃ ram q, post ram q

/-- The epilogue computes the measured return from any processor and
physical memory realizing the checked service response. -/
theorem RetireRun.observeFrom (run : RetireRun flags ok back out)
    (status : (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = code.truncate 32)
    (zero : (code.truncate 32 == 0) = ok)
    {d : Dialect} {initial q : Regs} (cpu : Tested d) (page : bias % pageBytes = 0)
    (concrete : Realizes true bias initial back ram q) :
    RamRun bias (VerifyObserved flags ok code back out bias) ram (cycles d.cpu 12 q) := by
  obtain ⟨_, _, executed, same, pc, fs, restored, value⟩ := run
  obtain ⟨top, bx, bp, r12, r13, r14, r15⟩ := restored
  apply (executed cpu page concrete).mono
  intro ram q result
  obtain ⟨bytes, _, _, rip, regs, _, thread⟩ := result
  have answer := (regs .rax (by decide)).trans value
  have word := (bytes.statusWord flags).trans status
  exact ⟨rip.trans pc, (thread rfl).1.trans fs, (regs .rsp (by decide)).trans top,
    (regs .rbx (by decide)).trans bx, (regs .rbp (by decide)).trans bp,
    (regs .r12 (by decide)).trans r12, (regs .r13 (by decide)).trans r13,
    (regs .r14 (by decide)).trans r14, (regs .r15 (by decide)).trans r15,
    answer, word, by rw [answer]; cases ok <;> decide, by rw [word]; exact zero,
    regs, same ▸ bytes⟩

/-- All resolutions of the processor requests have the measured public
RAX, status, return link, restored registers and unchanged user bytes. -/
theorem RetireRun.observe (run : RetireRun flags ok back out)
    (status : (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = code.truncate 32)
    (zero : (code.truncate 32 == 0) = ok) :
    VerifyCycles flags ok code back out := by
  have ready := run.1
  have path := run.2.1
  intro d bias cpu page f
  have concrete := realizes_entry (tls := true) back bias f ready.unknown path.pc
    (by intro _; rw [ready.tls]; decide)
  have observed : RamRun bias (VerifyObserved flags ok code back out bias)
      (ramImage bias back.mem) (cycles d.cpu 12 (entryRegs back f)) := by
    exact run.observeFrom status zero cpu page concrete
  exact ⟨observed, observed.result⟩

#assert_axioms Backs.statusWord
#assert_axioms VerifyObserved
#assert_axioms VerifyCycles
#assert_axioms RetireRun.observeFrom
#assert_axioms RetireRun.observe

end BtcLean.Impl.ISA.X86.Rattle
