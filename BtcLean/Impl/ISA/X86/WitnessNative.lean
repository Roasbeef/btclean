import BtcLean.Impl.ISA.X86.VerifyTwoScripts
import BtcLean.Impl.ISA.X86.WitnessBranch
import BtcLean.Impl.ISA.X86.WitnessVerdict

/-!
  # VerifyScript for a native witness program on x86-64

  The locking script is OP_0 and a push of the program. VerifyScript runs
  both scripts, finds the program and gives it to VerifyWitnessProgram.

  Checked claims:
  * From its entry to its return VerifyScript has the verdict and the status
    of the reference rule, for every simple unlocking script and every program
    of 2 to 40 bytes for which VerifyWitnessProgram has them.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (SimpleScript versionZeroScript witnessProgram_versionZero
  eval_versionZero)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (SpendContext verifyScript verifyWitnessProgram)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs table tx cache : Word} {R : VerifyCall} {mine : List (Word × Nat)} {k n need : Nat}
  {u : State} {post : State → Prop} {ctx : SpendContext} {flags : Script.Flags}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {sig lock program : List UInt8} {witness stack rows : List (List UInt8)}

/-- The rule for a locking script that is a witness program of version 0,
once both scripts have run. -/
theorem verify_program (on : flags.witness = true)
    (some : Script.witnessProgram? lock = some (0, program))
    (first : Script.eval flags .base (ctx.signatureChecker none none) 0 sig [] = .ok stack)
    (second : Script.eval flags .base (ctx.signatureChecker none none) 0 lock stack = .ok rows)
    (top : topTrue rows = true) :
    verifyScript flags ctx sig lock witness =
      if sig = [] then verifyWitnessProgram flags ctx witness 0 program false
      else .error .witnessMalleated := by
  unfold verifyScript
  rw [legacyStacks_top first second, top, on, some, program_notHash some]
  by_cases empty : sig = []
  · cases verdict : verifyWitnessProgram flags ctx witness 0 program false <;>
      simp [empty, verdict, bind, Except.bind, Except.map]
  · simp [empty, bind, Except.bind]

/-- OP_0 and the push are two simple tokens. -/
theorem versionZero_simple (high : program.length ≤ 40) :
    SimpleScript 2 (versionZeroScript program) := by
  have push : SimpleScript 1 (Script.pushEncoding program) := by
    simpa using SimpleScript.done.push (n := 0) (data := program) (by omega)
  exact .token (Script.Token.read_pushEncoding (data := []) (by decide) _) (.inl (by decide)) push

/-- The flag word has 32 bits. -/
theorem flagsWord (flags : Script.Flags) :
    ((Eval.Consensus.argument flags).truncate 32).zeroExtend 64 =
      Eval.Consensus.argument flags := by
  cases flags
  decide +revert +kernel

/-- VerifyScript has the result of the reference rule. -/
theorem verifyNative (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (active : flags.witness = true)
    (entry : VerifyEntry p H S base fs R mine (k + scriptRequests (need + 1) 2 n) u)
    (simple : SimpleScript n R.sigCode) (few : n ≤ 1000)
    (lock : R.lockCode = versionZeroScript program) (low : 2 ≤ program.length)
    (high : program.length ≤ 40)
    (runs : R.sigCode = [] → Witness.ProgramRuns p H lib S base fs program R.flags R.checker
      R.witness need (verifyWitnessProgram flags ctx R.items 0 program false))
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨-, on, clean, plain⟩ := flagMasks flags
  have wide := flagsWord flags
  rw [← spend.flagsArg] at on plain clean wide
  rw [active, ite_eq_left rfl] at on
  have some : Script.witnessProgram? R.lockCode = some (0, program) :=
    lock ▸ witnessProgram_versionZero low high
  refine runBoth services fixed spend p2sh entry simple few (lock ▸ versionZero_simple high)
    (fun v out cap rows out' cap' rows' _ done => ?_) next
  refine afterWitness fixed code wide plain clean (by rw [witnessFlag, on]; decide) some runs
    done.stage (fun empty => ?_) done.site done.out_ done.stop fun w ended => next w ?_
  · have second := done.second
    have first := done.first
    rw [empty, Script.Interpreter.eval_nil] at first
    rw [← Except.ok.inj first, lock, eval_versionZero _ _ (by omega)] at second
    have two := congrArg List.length (Except.ok.inj second)
    rw [stackItems_length] at two
    exact List.length_eq_two.mp two.symm
  · rw [verify_program active some done.first done.second done.top]
    by_cases empty : R.sigCode = []
    · simpa only [empty, ↓reduceIte] using ended
    · rw [ite_eq_right empty] at ended ⊢
      exact ended

end BtcLean.Impl.ISA.X86.ScriptHash
