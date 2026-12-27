import BtcLean.Impl.ISA.Spend.WitnessVersions
import BtcLean.Impl.ISA.X86.CoreTaprootVerdict
import BtcLean.Impl.ISA.X86.WitnessEvery
import BtcLean.Impl.ISA.X86.WitnessProgramLater

/-!
  # VerifyWitnessProgram for every version before Taproot on x86-64

  Only a version 1 program of 32 bytes outside P2SH follows the Taproot
  rules, and only under the TAPROOT flag. All other programs are covered here.

  Checked claims:
  * `runs_free`: the function accepts every witness for a program without a
    rule.
  * `runs_early`: it has the reference verdict for every program that does not
    follow the Taproot rules.
  * `runs_taproot`: a verdict for a call with version 1 outside P2SH is one
    for the call that VerifyScript makes.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (Free)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.ScriptHash (VerifyCall VerifySpend)
open BtcLean.Script (CheckContext SpendError verifyWitnessProgramBy)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs table tx cache src flagsWord checker vec : Word} {R : VerifyCall} {rows : List StackRow}
  {need version k : Nat} {flags : Script.Flags} {ctx : CheckContext} {C : ProgramCall}
  {mine : List (Word × Nat)} {u : State} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {program : List UInt8} {wrapped : Bool}
  {verdict : Except SpendError Unit} {zero : Prop}

/-- Consensus never sets the flag for upgradable witness programs. -/
private theorem upgradableOff (flags : Script.Flags) :
    Eval.Consensus.argument flags &&& 4096#64 = 0 := by
  cases flags
  decide +revert +kernel

/-- A call for version 1 outside P2SH in the form of the Taproot proofs. -/
private theorem taprootEntry (entry : ProgramEntry p H S base fs C vec mine k u (word 1))
    (nested : (readLE u.mem (C.sp + 736#64) 4).truncate 8 = 0#8) :
    CoreTaproot.Entry p H S base fs C vec mine k u where
  call :=
    { entry with
      top := by simp [put_apply, entry.top]
      saved := fun j mem => by
        have other : j ≠ 6 := by rintro rfl; exact absurd mem (by decide)
        simpa [put_apply, other] using entry.saved j mem
      witnessArg := by simp [put_apply, entry.witnessArg]
      versionArg := by simp [put_apply]
      programArg := by simp [put_apply, entry.programArg]
      flagsArg := by simpa [put_apply] using entry.flagsArg
      checkerArg := by simp [put_apply, entry.checkerArg]
      errArg := by simp [put_apply, entry.errArg] }
  versionArg := entry.versionArg
  bareArg := nested

/-- A verdict for version 1 outside P2SH holds for the call that VerifyScript
makes. -/
theorem runs_taproot
    (runs : CoreTaproot.Runs p H lib S base fs program flagsWord checker vec need verdict) :
    ProgramRuns p H lib S base fs 1 false program flagsWord checker vec need verdict :=
  fun hash flags' checker' setting entry nested next =>
    runs hash flags' checker' setting (taprootEntry entry nested) fun v =>
      next v _ fun _ _ => rfl

/-- The function accepts every witness for a program without a rule. Here it
does not need the TAPROOT flag. -/
private theorem runs_later (main : VerifySpend p H lib S base R table tx cache ctx flags)
    (spend : WitnessSpend p H lib S base R table tx cache src rows ctx zero)
    (free : Free flags version program wrapped) (small : version ≤ 16)
    (other : ¬(version = 1 ∧ program.length = 32 ∧ wrapped = false)) :
    ProgramRuns p H lib S base fs version wrapped program R.flags R.checker R.witness 0
      (verifyWitnessProgramBy flags ctx R.items version program wrapped) := by
  intro C mine k u post hash flags' checker' setting entry nested next
  subst hash
  rw [free.accepted] at next
  exact programLater setting spend.input entry free.1 (by omega) nested other
    (by rw [flags', main.flagsArg, upgradableOff]) fun v status =>
      next v status fun _ bad => by cases bad

/-- The function accepts every witness for a program without a rule. -/
theorem runs_free (main : VerifySpend p H lib S base R table tx cache ctx flags)
    (spend : WitnessSpend p H lib S base R table tx cache src rows ctx zero)
    (free : Free flags version program wrapped) (small : version ≤ 16) :
    ProgramRuns p H lib S base fs version wrapped program R.flags R.checker R.witness 0
      (verifyWitnessProgramBy flags ctx R.items version program wrapped) := by
  by_cases taproot : version = 1 ∧ program.length = 32 ∧ wrapped = false
  · obtain ⟨rfl, size, rfl⟩ := taproot
    have off : flags.taproot = false := by
      by_contra on
      exact free.2 (by simpa using on) ⟨rfl, size, rfl⟩
    rw [main.flagsArg, ← spend.items]
    exact runs_taproot (CoreTaproot.runs_withoutFlag spend.input size off)
  · exact runs_later main spend free small taproot

/-- VerifyWitnessProgram has the verdict of the reference rule for every
program that does not follow the Taproot rules. -/
theorem runs_early (services : Interpreter.Services p H lib S base encode pair)
    (main : VerifySpend p H lib S base R table tx cache ctx flags)
    (spend : WitnessSpend p H lib S base R table tx cache src rows ctx zero)
    (runs : version = 0 → zero)
    (small : version ≤ 16) (early : version ≠ 0 → Free flags version program wrapped)
    (numbers : verifyWitnessProgramBy flags ctx R.items version program wrapped =
      .error (.script .invalidNumber) → Interpreter.Throws p H lib S base) :
    ProgramRuns p H lib S base fs version wrapped program R.flags R.checker R.witness
      (requests R.items) (verifyWitnessProgramBy flags ctx R.items version program wrapped) := by
  by_cases first : version = 0
  · subst first
    exact runs_zero services main spend (runs rfl) numbers
  · exact runs_more (runs_free main spend (early first) small) (Nat.zero_le _)

end BtcLean.Impl.ISA.X86.Witness
