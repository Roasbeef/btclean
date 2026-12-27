import BtcLean.Impl.ISA.X86.InterpreterProgram
import BtcLean.Impl.ISA.X86.VerifyTwoScripts
import BtcLean.Impl.ISA.X86.WitnessBranch
import BtcLean.Impl.ISA.X86.WitnessNativeRules
import BtcLean.Impl.ISA.X86.WitnessVerdict

/-!
  # VerifyScript for a native witness program on x86-64

  The locking script is OP_0 and a push of the program. VerifyScript runs
  both scripts, finds the program and gives it to VerifyWitnessProgram.

  Checked claims:
  * From its entry to its return VerifyScript has the verdict and the status
    of the reference rule, for every unlocking script that EvalScript runs
    like the reference and every program of 2 to 40 bytes for which
    VerifyWitnessProgram has them.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (eval_witnessProgram)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (CheckContext verifyScriptBy verifyWitnessProgramBy)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs table tx cache : Word} {R : VerifyCall} {mine : List (Word × Nat)}
  {k n need first version : Nat} {u : State} {post : State → Prop} {ctx : CheckContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {sig lock program : List UInt8} {witness stack rows : List (List UInt8)}

/-- VerifyScript has the result of the reference rule. Only a spend whose
verdict is the one for the program needs the run of VerifyWitnessProgram. -/
theorem verifyNative (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (active : flags.witness = true)
    (entry : VerifyEntry p H S base fs R mine (k + runRequests (need + 1) (23 * 2) n first) u)
    (unlock : Runnable (Throws p H lib S base) .base flags ctx first R.sigCode [])
    (bound : ∀ stack, Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0
      R.sigCode [] =
      .ok stack → stack.length ≤ n) (few : n ≤ 1000)
    (some : Script.witnessProgram? R.lockCode = some (version, program))
    (runs : verifyScriptBy flags ctx R.sigCode R.lockCode R.items =
        verifyWitnessProgramBy flags ctx R.items version program false →
      Witness.ProgramRuns p H lib S base fs version false program R.flags R.checker R.witness need
        (verifyWitnessProgramBy flags ctx R.items version program false))
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨-, on, clean, plain⟩ := flagMasks flags
  have wide := flagsWord flags
  rw [← spend.flagsArg] at on plain clean wide
  rw [active, ite_eq_left rfl] at on
  refine runBoth services fixed spend p2sh entry unlock bound few
    (fun _ _ => runnable_program some)
    (fun v out cap rows out' cap' rows' _ done => ?_) next
  have whole := verify_program (witness := R.items) active some done.first done.second done.top
  refine afterWitness fixed code wide plain clean (by rw [witnessFlag, on]; decide) some
    (fun empty => runs (whole.trans (ite_eq_left empty)))
    done.stage (fun empty => ?_) done.site done.out_ done.stop fun w ended => next w ?_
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

end BtcLean.Impl.ISA.X86.ScriptHash
