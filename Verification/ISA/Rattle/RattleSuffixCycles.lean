import RattleSuffixService
import RattleVerifyObserved

/-!
  # The processor runs spanning the last array release

  The CALL writes the response link to physical memory. The concrete
  response uses that link and resumes the verifier on the same RAM.
  Neither processor run counts instructions of the external service.

  Checked claims:
  * Eleven cycles reach the linked request with its actual capacity.
  * Twelve more cycles observe zero in RAX and error 15 in memory.
  * Every allowed choice of flags admits a processor completion.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle.FullSuffix

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open SpendImages (coreAMD64VerifyScriptBase)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.Full (LastArray)
open VerifyWitness (sp)
open _root_.X86.Decode (Dialect)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {pre call back out : State} {array : Word} {capacity : Nat}
  {initial q : Regs} {bias : Nat} {ram : Contents} {d : Dialect}

/-- The same physical memory and control state feed the caller's final
twelve cycles for every arithmetic flag choice at the response. -/
def Response (flags : Script.Flags) (array : Word) (capacity : Nat)
    (call back out : State) (d : Dialect) (bias : Nat) (initial : Regs)
    (ram : Contents) (q : Regs) : Prop :=
  Realizes true bias initial call ram q ∧ RequestObserved array capacity bias ram q ∧
    ∀ f : _root_.X86.Flags,
      let r := arrayReply bias ram q f
      let post := VerifyObserved flags false 15 back out bias
      Realizes true bias initial back ram r ∧ r.rip = coreAMD64VerifyScriptBase + 836 ∧
        r.gpr.get .rsp = sp + 1872 ∧ r.gpr.get .rax = 0 ∧
        RamRun bias post ram (cycles d.cpu 12 r) ∧ ∃ bytes t, post bytes t

/-- Every processor state reaching the checked request takes the concrete
service response to the measured caller return with status 15. -/
theorem response (h : LastArray flags array capacity pre call back)
    (run : RetireRun flags false back out)
    (status : (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = 15)
    (cpu : Tested d) (page : bias % pageBytes = 0)
    (active : Realizes true bias initial call ram q) :
    Response flags array capacity call back out d bias initial ram q := by
  refine ⟨active, observed h active, ?_⟩
  intro f
  have linked := responded h active f
  have done := run.observeFrom (code := 15) status (by decide) cpu page linked
  refine ⟨linked, linked.2.2.2.1.trans run.1.pc, ?_, ?_, done, done.result⟩
  · exact (linked.2.2.2.2.1 .rsp (by decide)).trans run.1.top
  exact (linked.2.2.2.2.1 .rax (by decide)).trans (by rw [resumed h]; rfl)

/-- The eleven processor cycles up to the last array call retain the
verifier's thread base for the guard check in the epilogue. -/
theorem reached (h : LastArray flags array capacity pre call back)
    (cpu : Tested d) (page : bias % pageBytes = 0)
    (start : Realizes true bias initial { pre with flags := .unknown } ram q) :
    RamRun bias (Realizes true bias initial call) ram (cycles d.cpu 11 q) := by
  obtain ⟨bytes, ctl, quiet, pc, gprs, flags, thread⟩ := start
  apply ((request h).1 cpu page
    ⟨bytes, ctl, quiet, pc, gprs, flags, by intro bad; contradiction⟩).mono
  intro state r result
  obtain ⟨memory, preserved, ordinary, rip, regs, same, _⟩ := result
  refine ⟨memory, preserved, ordinary, rip, regs, same, ?_⟩
  intro _
  rw [preserved.fs, ← ctl.fs, h.request.2.1.2.1]
  exact thread rfl

/-- The tested processors reach the actual array service, then complete
the verified return at every page-aligned RAM offset and initial flags. -/
def ReleaseCycles (flags : Script.Flags) (array : Word) (capacity : Nat)
    (pre call back out : State) : Prop :=
  ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
    ∀ f : _root_.X86.Flags,
      let q := entryRegs pre f
      let post := Response flags array capacity call back out d bias q
      RamRun bias post (ramImage bias pre.mem) (cycles d.cpu 11 q) ∧ ∃ ram r, post ram r

/-- The supplied request and reply determine both executions and all
observations at the public return, including the exact status word. -/
theorem execute (h : LastArray flags array capacity pre call back)
    (run : RetireRun flags false back out)
    (status : (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = 15) :
    ReleaseCycles flags array capacity pre call back out := by
  intro d bias cpu page f
  have concrete := realizes_entry (tls := true) { pre with flags := .unknown } bias f rfl
    (by change pre.pc.toNat < _; rw [h.pc]; decide)
    (by intro _; change pre.fsBase.toNat < _; rw [h.tls]; decide)
  have result := (reached h cpu page concrete).mono
    (fun _ _ active => response h run status cpu page active)
  exact ⟨result, result.result⟩

#assert_axioms Response
#assert_axioms response
#assert_axioms reached
#assert_axioms ReleaseCycles
#assert_axioms execute

end BtcLean.Impl.ISA.X86.Rattle.FullSuffix
