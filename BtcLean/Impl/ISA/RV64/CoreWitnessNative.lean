import BtcLean.Impl.ISA.RV64.CoreEvalProgram
import BtcLean.Impl.ISA.RV64.CoreVerifyTwoScripts
import BtcLean.Impl.ISA.RV64.CoreWitnessBranch
import BtcLean.Impl.ISA.X86.WitnessNativeRules

/-!
  # VerifyScript for a native witness program on RV64

  The locking script is a push of the version and a push of the program.
  VerifyScript runs both scripts, finds the program and gives it to
  VerifyWitnessProgram.

  Checked claims:
  * From its entry to its return VerifyScript has the verdict and the status
    of the reference rule, for every unlocking script whose opcodes have a
    proof and every program of 2 to 40 bytes for which VerifyWitnessProgram
    has them.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (eval_witnessProgram)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus flagMasks verify_program)
open BtcLean.Script (CheckContext verifyScriptBy verifyWitnessProgramBy)
open BtcLean.Secp256k1 (Point)
open CoreEval
open CoreSpend hiding Linked

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {table tx cache : Word} {R : VerifyCall} {mine : List (Word × Nat)}
  {k n need unlock version : Nat} {u : State} {post : State → Prop} {ctx : CheckContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {program : List UInt8}

/-- VerifyScript has the result of the reference rule. Only a spend whose
verdict is the one for the program needs the run of VerifyWitnessProgram. -/
theorem verifyNative (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (active : flags.witness = true)
    (entry : VerifyEntry p H S base R mine (k + scriptRequests (need + 1) (24 * 2) n unlock) u)
    (sig : Runnable (Throws p H lib S base) .base flags ctx unlock R.sigCode [])
    (bound : ∀ stack, Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0
      R.sigCode [] =
      .ok stack → stack.length ≤ n) (few : n ≤ 1000)
    (some : Script.witnessProgram? R.lockCode = some (version, program))
    (runs : verifyScriptBy flags ctx R.sigCode R.lockCode R.items =
        verifyWitnessProgramBy flags ctx R.items version program false →
      CoreWitness.ProgramRuns p H lib S base R.cell version false program R.flags R.checker
        R.witness need (verifyWitnessProgramBy flags ctx R.items version program false))
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨-, on, clean, plain⟩ := flagMasks flags
  rw [← spend.flagsArg] at on plain clean
  rw [active, ite_eq_left rfl] at on
  refine runBoth services fixed spend p2sh entry sig (fun stack done => ⟨bound stack done,
    runnable_program some⟩) few
    (fun v out cap rows out' cap' rows' _ done => ?_) next
  have whole := verify_program (witness := R.items) active some done.first done.second done.top
  refine afterWitness fixed code plain clean (by rw [witnessFlag, on]; decide) some
    (fun empty => runs (whole.trans (ite_eq_left empty))) done.stage (fun empty => ?_)
    done.site fun w ended => next w ?_
  · have second := done.second
    have first := done.first
    rw [empty, Script.Interpreter.eval_nil] at first
    obtain ⟨item, pushed⟩ := eval_witnessProgram (flags := flags) some
      (ctx.spendChecker.signatureChecker none none)
    rw [← Except.ok.inj first, pushed] at second
    have two := congrArg List.length (Except.ok.inj second)
    rw [stackItems_length] at two
    exact List.length_eq_two.mp two.symm
  · rw [whole]
    by_cases empty : R.sigCode = []
    · simpa only [empty, ↓reduceIte] using ended
    · rw [ite_eq_right empty] at ended ⊢
      exact ended

end BtcLean.Impl.ISA.RV64.CoreScriptHash
