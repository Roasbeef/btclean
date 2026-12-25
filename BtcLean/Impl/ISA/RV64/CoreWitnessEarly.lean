import BtcLean.Impl.ISA.RV64.CoreEvalEvery
import BtcLean.Impl.ISA.RV64.CoreProgramLater
import BtcLean.Impl.ISA.RV64.CoreWitnessVerdict
import BtcLean.Impl.ISA.Spend.WitnessValid
import BtcLean.Impl.ISA.Spend.WitnessVersions

/-!
  # VerifyWitnessProgram for every version before Taproot on RV64

  Every opcode of EvalScript has a proof. So nothing about the witness script
  is assumed. Only a version 1 program of 32 bytes outside P2SH follows the
  Taproot rules, and only under the TAPROOT flag.

  Checked claims:
  * `runs_zero`: VerifyWitnessProgram has the verdict and the error of the
    reference for every version 0 program of any size and every witness,
    unless the reference stops at a number that is too long. For a program of
    32 bytes the witness has at most 1101 items.
  * `runs_free`: the function accepts every witness for a program without a
    rule.
  * `runs_early`: it has the reference verdict for every program that does not
    follow the Taproot rules.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (Free program_numbers)
open BtcLean.Script (SpendContext SpendError verifyWitnessProgram)
open BtcLean.Secp256k1 (Point)
open CoreEval (Services Throws runnable_all)
open CoreScriptHash (VerifyCall VerifySpend)
open CoreSpend hiding Linked

/-- The length of the script in a P2WSH witness, which is its last item. -/
def scriptLength (witness : List (List UInt8)) : Nat := (witness.getLast?.getD []).length

/-- The storage requests that suffice for a version 0 program. Every opcode
needs at most 402 of them. -/
def requests (witness : List (List UInt8)) : Nat :=
  403 * scriptLength witness + witness.length + 123

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {cell table tx cache src flagsWord checker vec : Word} {R : VerifyCall} {rows : List StackRow}
  {need larger version : Nat} {flags : Script.Flags} {ctx : SpendContext}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {program : List UInt8}
  {wrapped : Bool} {verdict : Except SpendError Unit}

/-- A larger bound on the storage requests is also a bound. -/
theorem runs_more
    (runs : ProgramRuns p H lib S base cell version wrapped program flagsWord checker vec need
      verdict) (le : need ≤ larger) :
    ProgramRuns p H lib S base cell version wrapped program flagsWord checker vec larger
      verdict := by
  intro C mine k u post cell' hash flags' checker' setting entry nested next
  refine runs cell' hash flags' checker' setting
    { entry with work := HeapWork.fewer (n := larger - need) ?_ } nested next
  rw [show k + need + (larger - need) = k + larger by omega]
  exact entry.work

/-- VerifyWitnessProgram has the verdict of the reference rule for every
version 0 program. -/
theorem runs_zero (services : Services p H lib S base encode pair)
    (main : VerifySpend p H S base R table tx cache ctx flags)
    (spend : WitnessSpend p H S base R table tx cache src rows ctx)
    (few : program.length = 32 → R.items.length ≤ 1101)
    (numbers : verifyWitnessProgram flags ctx R.items 0 program wrapped =
      .error (.script .invalidNumber) → Throws p H lib S base) :
    ProgramRuns p H lib S base cell 0 wrapped program R.flags R.checker R.witness
      (requests R.items) (verifyWitnessProgram flags ctx R.items 0 program wrapped) := by
  by_cases key : program.length = 20
  · exact runs_more (runs_keyHash services main spend key) (by unfold requests; omega)
  by_cases script : program.length = 32
  · refine runs_more (runs_scriptHash (need := 403 * scriptLength R.items) services main spend
      script (few script) fun init code items same => ?_) (by unfold requests; omega)
    have length : scriptLength R.items = code.length := by
      rw [items, scriptLength, List.getLast?_append, List.getLast?_singleton]
      rfl
    rw [length]
    exact fun fit => runnable_all fun bad => numbers (by_contra fun fine =>
      program_numbers script items same fit fine bad)
  · exact runs_more (runs_wrongSize services spend key script) (Nat.zero_le _)

/-- Consensus never sets the flag for upgradable witness programs. -/
private theorem upgradable_off (flags : Script.Flags) :
    X86.Eval.Consensus.argument flags &&& 4096#64 = 0 := by
  cases flags
  decide +revert +kernel

/-- Without the TAPROOT flag its bit is off. -/
private theorem taproot_off (flags : Script.Flags) : flags.taproot = false →
    X86.Eval.Consensus.argument flags &&& 131072#64 = 0 := by
  cases flags
  decide +revert +kernel

/-- The function accepts every witness for a program without a rule. -/
theorem runs_free (services : Services p H lib S base encode pair)
    (main : VerifySpend p H S base R table tx cache ctx flags)
    (spend : WitnessSpend p H S base R table tx cache src rows ctx)
    (free : Free flags version program wrapped) (small : version ≤ 16) :
    ProgramRuns p H lib S base cell version wrapped program R.flags R.checker R.witness 0
      (verifyWitnessProgram flags ctx R.items version program wrapped) := by
  intro C mine k u post cell' hash flags' checker' setting entry nested next
  subst hash
  rw [free.accepted] at next
  have done := fun v status => next v status fun _ bad => by cases bad
  by_cases taproot : version = 1 ∧ C.hash.length = 32 ∧ wrapped = false
  · obtain ⟨rfl, size, rfl⟩ := taproot
    have off : flags.taproot = false := by
      by_contra on
      exact free.2 (by simpa using on) ⟨rfl, size, rfl⟩
    exact programInactive setting services.sha spend.input entry nested size
      (by rw [flags', main.flagsArg, taproot_off flags off]) fun v => done v 0
  · exact programLater setting services.sha spend.input entry free.1 (by omega) nested taproot
      (by rw [flags', main.flagsArg, upgradable_off]) done

/-- VerifyWitnessProgram has the verdict of the reference rule for every
program that does not follow the Taproot rules. -/
theorem runs_early (services : Services p H lib S base encode pair)
    (main : VerifySpend p H S base R table tx cache ctx flags)
    (spend : WitnessSpend p H S base R table tx cache src rows ctx) (small : version ≤ 16)
    (early : version ≠ 0 → Free flags version program wrapped)
    (few : version = 0 → program.length = 32 → R.items.length ≤ 1101)
    (numbers : verifyWitnessProgram flags ctx R.items version program wrapped =
      .error (.script .invalidNumber) → Throws p H lib S base) :
    ProgramRuns p H lib S base cell version wrapped program R.flags R.checker R.witness
      (requests R.items) (verifyWitnessProgram flags ctx R.items version program wrapped) := by
  by_cases zero : version = 0
  · subst zero
    exact runs_zero services main spend (few rfl) numbers
  · exact runs_more (runs_free services main spend (early zero) small) (Nat.zero_le _)

end BtcLean.Impl.ISA.RV64.CoreWitness
