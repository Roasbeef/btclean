import RattleEmptyObserved

/-!
  # A 62-cycle execution of the empty signature branch

  Checked claims:
  * The key check, its return, the empty stack item and handler RET form one processor run.
  * All incoming arithmetic flags and all allowed RAM resolutions give the same result.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.Btcd.RiscV (readLE_store64 DisjointRead)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.EngineWitness (window separate live old initial)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.EngineWitness (permissions readable writable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

variable {m : Memory} {sig : List UInt8} {key : BtcLean.Script.Token}
  {h : List UInt8} {a s t e z : State} {flags : BtcLean.Script.Flags}

open _root_.X86.Decode (Dialect)

/-- All completions of the 62 cycles from the second pop return agree
on the dispatcher state and the false item. At least one completion
exists for each tested processor, translation and initial flag word. -/
def EmptyCycles (a s f : State) : Prop :=
  Runs false { s with flags := .unknown } f 62 ∧
  ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
    ∀ flags : _root_.X86.Flags,
      let initial := entryRegs s flags
      let post := fun ram q =>
        Realizes false bias initial f ram q ∧ EmptyObserved a bias ram q
      RamRun bias post (ramImage bias s.mem) (cycles d.cpu 62 initial) ∧
        ∃ ram q, post ram q

/-- The nil signature invocation reaches the same handler return under
every permitted processor choice. CALL and both RET instructions share
one physical stack. The return has an empty item and a nil Go error. -/
theorem empty_handler
    (pops : CheckSigPopped m sig ⟨0, []⟩ key a s)
    (check : CheckSigCall m sig h ⟨0, []⟩ key z a)
    (code : CheckSigCode a.mem) (env : Setup permissions live old a.mem)
    (program : readLE s.mem (window 0 + 392) 8 = 0)
    (wordAt : readLE s.mem (window 0 + 0) 4 = btcdFlagArgument flags)
    (taproot : readLE s.mem (window 0 + 424) 8 = 0) :
    ∃ t e f, EmptyEncodingCall sig key a s t ∧
      EncodingReturned permissions (checkFrame + 240) t e ∧
      SigOrigin a e (btcdFlagArgument flags) ∧ SigStored a e f ∧ EmptyCycles a s f := by
  obtain ⟨user, _, e, _, head, rfl, _, t, call, back⟩ :=
    empty_round_trip pops code program wordAt taproot
  have origin := call.origin pops check back taproot wordAt
  obtain ⟨_, _, f, _, tail, rfl, result⟩ := empty_resume call pops check back origin code env
  refine ⟨t, e, f, call, back, origin, result, ?_⟩
  have both : Runs false { s with flags := .unknown } f 62 := Runs.append head tail
  refine ⟨both, ?_⟩
  intro d bias cpu page flags
  have first := realizes_entry (tls := false) { s with flags := .unknown } bias flags
    rfl user (by intro h; contradiction)
  have run := (both cpu page first).mono
    (fun _ _ real => And.intro real (observe_empty origin result real))
  exact ⟨run, run.result⟩

#assert_axioms empty_handler

end BtcLean.Impl.ISA.X86.Rattle
