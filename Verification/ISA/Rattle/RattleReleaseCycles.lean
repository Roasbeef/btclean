import RattleReleaseService
import RattleVerifyObserved

/-!
  # One physical execution across the sized-delete boundary

  The processor reaches the exact request and uses the existing
  external delete response. The same RAM and processor fields feed
  the return block. No instructions of the external service are counted.

  Checked claims:
  * Eleven processor cycles establish the call and preserve the thread.
  * The actual response feeds twelve cycles through RET for every flag choice.
  * Both stages have concrete completions and the same public observations.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.SpendImages
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open VerifyWitness (sp)
open _root_.X86.Decode (Dialect)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {ok : Bool} {pre call back out : State} {array code : Word}
  {initial q : Regs} {bias : Nat} {ram : Contents} {d : Dialect}

/-- The measured response and the actual physical call share all
bytes and their control state. Each response flag setting feeds the
twelve cycles through RET on that same physical memory. -/
def ArrayResponse (flags : Script.Flags) (ok : Bool) (array code : Word)
    (call back out : State) (d : Dialect) (bias : Nat) (initial : Regs)
    (ram : Contents) (q : Regs) : Prop :=
  Realizes true bias initial call ram q ∧ ArrayObserved ok array bias ram q ∧
    ∀ f : _root_.X86.Flags,
      let r := arrayReply bias ram q f
      let post := VerifyObserved flags ok code back out bias
      Realizes true bias initial back ram r ∧ r.rip = coreAMD64VerifyScriptBase + 836 ∧
        r.gpr.get .rsp = sp + 1872 ∧ r.gpr.get .rax = 0 ∧
        RamRun bias post ram (cycles d.cpu 12 r) ∧ ∃ bytes t, post bytes t

/-- The checked request and actual response preserve FS and feed
the same guarded return for every processor and service choice. -/
theorem ArrayCall.response (h : ArrayCall ok array pre call back)
    (run : RetireRun flags ok back out)
    (status : (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = code.truncate 32)
    (zero : (code.truncate 32 == 0) = ok) (cpu : Tested d) (page : bias % pageBytes = 0)
    (active : Realizes true bias initial call ram q) :
    ArrayResponse flags ok array code call back out d bias initial ram q := by
  refine ⟨active, h.observed active, ?_⟩
  intro f
  have ready := h.responded active f
  have done := run.observeFrom status zero cpu page ready
  refine ⟨ready, ready.2.2.2.1.trans run.1.pc, ?_, ?_, done, done.result⟩
  · exact (ready.2.2.2.2.1 .rsp (by decide)).trans run.1.top
  exact (ready.2.2.2.2.1 .rax (by decide)).trans (by rw [h.resumed]; rfl)

/-- Eleven cycles reach the actual linked service and preserve the
thread base regardless of the incoming arithmetic flags. -/
theorem ArrayCall.reached (h : ArrayCall ok array pre call back)
    (cpu : Tested d) (page : bias % pageBytes = 0)
    (start : Realizes true bias initial { pre with flags := .unknown } ram q) :
    RamRun bias (Realizes true bias initial call) ram (Rattle.cycles d.cpu 11 q) := by
  obtain ⟨bytes, ctl, quiet, pc, gprs, flags, thread⟩ := start
  apply (h.cycles cpu page ⟨bytes, ctl, quiet, pc, gprs, flags, by intro bad; contradiction⟩).mono
  intro state r result
  obtain ⟨memory, preserved, ordinary, rip, regs, same, _⟩ := result
  refine ⟨memory, preserved, ordinary, rip, regs, same, ?_⟩
  intro _
  rw [preserved.fs, ← ctl.fs, h.request.2.1.2.1]
  exact thread rfl

/-- The observed call, response and return for both tested processor
configurations, every page-aligned physical offset and all input flags.
A concrete processor completion exists at each boundary. -/
def ReleaseCycles (flags : Script.Flags) (ok : Bool) (array code : Word)
    (pre call back out : State) : Prop :=
  ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
    ∀ f : _root_.X86.Flags,
      let q := entryRegs pre f
      let post := ArrayResponse flags ok array code call back out d bias q
      RamRun bias post (ramImage bias pre.mem) (cycles d.cpu 11 q) ∧ ∃ ram r, post ram r

/-- All choices in the two executions and the intervening external
reply give exactly the checked public verdict and status. -/
theorem ArrayCall.execute (h : ArrayCall ok array pre call back)
    (run : RetireRun flags ok back out)
    (status : (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = code.truncate 32)
    (zero : (code.truncate 32 == 0) = ok) :
    ReleaseCycles flags ok array code pre call back out := by
  intro d bias cpu page f
  have concrete := realizes_entry (tls := true) { pre with flags := .unknown } bias f rfl
    (by change pre.pc.toNat < _; rw [h.pc]; decide)
    (by intro _; change pre.fsBase.toNat < _; rw [h.tls]; decide)
  have observed := (h.reached cpu page concrete).mono
    (fun _ _ active => h.response run status zero cpu page active)
  exact ⟨observed, observed.result⟩

#assert_axioms ArrayResponse
#assert_axioms ArrayCall.response
#assert_axioms ArrayCall.reached
#assert_axioms ReleaseCycles
#assert_axioms ArrayCall.execute

end BtcLean.Impl.ISA.X86.Rattle
