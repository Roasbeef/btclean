import BtcLean.Impl.ISA.RV64.CoreBareVerify
import BtcLean.Impl.ISA.RV64.CoreNestedVerify
import BtcLean.Impl.ISA.RV64.CoreWitnessEarly
import BtcLean.Impl.ISA.RV64.CoreWitnessNative
import BtcLean.Impl.ISA.Spend.EarlySpend

/-!
  # VerifyScript on RV64 for every spend before Taproot

  Only a native version 1 program of 32 bytes follows the Taproot rules, and
  only under the TAPROOT flag. All scripts may use every opcode, and every hash
  and signature may be wrong.

  Checked claims:
  * `verifyProgram`: VerifyScript has the verdict and the status of the
    reference rule for every locking script that is another witness program.
  * `verifyNestedProgram`: so it has if the redeem script is a witness program
    of any version.
  * `verifyEarly`: so it has for every spend that does not follow the Taproot
    rules.
  * If the reference stops at a number that is too long, the outside functions
    must include the C++ exception runtime.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (Free RunsZero TaprootLock witnessVersion_le)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus verify_firstError scriptHash_form)
open BtcLean.Script (CheckContext verifyScriptBy verifyLegacyStacks verifyWitnessProgramBy)
open BtcLean.Secp256k1 (Point)
open CoreEval
open CoreSpend hiding Linked

/-- The storage requests that suffice for a spend with a witness program. -/
def programRequests (sig : List UInt8) (witness : List (List UInt8)) : Nat :=
  scriptRequests (CoreWitness.requests witness + 52) (24 * 3) 1000 (403 * sig.length)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {table tx cache src : Word} {R : VerifyCall} {rows : List StackRow}
  {mine : List (Word × Nat)} {k version : Nat} {u : State} {post : State → Prop}
  {ctx : CheckContext} {flags : Script.Flags} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {program redeem : List UInt8} {rest : List (List UInt8)}
  {zero : Prop}

/-- The unlocking script runs like the reference. -/
theorem unlockRuns (numbers : verifyScriptBy flags ctx R.sigCode R.lockCode R.items =
      .error (.script .invalidNumber) → Throws p H lib S base) :
    Runnable (Throws p H lib S base) .base flags ctx (403 * R.sigCode.length) R.sigCode [] :=
  runnable_all fun bad => numbers (verify_firstError bad)

/-- It leaves at most 1000 elements. -/
theorem unlockBound {sig : List UInt8} (stack : List (List UInt8))
    (ran : Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0 sig [] = .ok
      stack) :
    stack.length ≤ 1000 := Script.Interpreter.eval_stackCount_le (by simp) ran

/-- VerifyScript has the result of the reference rule if the locking script is
a witness program that does not follow the Taproot rules. -/
theorem verifyProgram (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table tx cache src rows ctx zero)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (entry : VerifyEntry p H S base R mine (k + programRequests R.sigCode R.items) u)
    (some : Script.witnessProgram? R.lockCode = some (version, program))
    (runs : version = 0 → zero)
    (early : version ≠ 0 → Free flags version program false)
    (numbers : verifyScriptBy flags ctx R.sigCode R.lockCode R.items =
      .error (.script .invalidNumber) → Throws p H lib S base)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  exact verifyNative (need := CoreWitness.requests R.items) services fixed code spend p2sh on
    (entryFewer entry (by unfold programRequests scriptRequests; omega)) (unlockRuns numbers)
    unlockBound le_rfl some (fun whole => CoreWitness.runs_early services spend witness runs
      (witnessVersion_le some) early
      (whole ▸ numbers)) next

/-- VerifyScript has the result of the reference rule if the redeem script of
a script hash is a witness program. -/
theorem verifyNestedProgram (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table tx cache src rows ctx zero)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (entry : VerifyEntry p H S base R mine (k + programRequests R.sigCode R.items) u)
    (yes : Script.isPayToScriptHash R.lockCode = true)
    (legacy : verifyLegacyStacks flags (ctx.spendChecker.signatureChecker none none) R.sigCode
      R.lockCode =
      .ok (redeem :: rest))
    (some : Script.witnessProgram? redeem = some (version, program))
    (runs : version = 0 → zero)
    (numbers : verifyScriptBy flags ctx R.sigCode R.lockCode R.items =
      .error (.script .invalidNumber) → Throws p H lib S base)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨hash, size, lock⟩ := scriptHash_form yes
  refine verifyNested (need := CoreWitness.requests R.items) services fixed code spend p2sh on entry
    (unlockRuns numbers) unlockBound le_rfl lock size (fun code rest' legacy' => ?_) some
    (fun whole => CoreWitness.runs_early services spend witness runs (witnessVersion_le some)
      (fun later => ⟨later, fun _ bad => by cases bad.2.2⟩)
      (whole ▸ numbers)) next
  rw [legacy] at legacy'
  exact (List.cons.inj (Except.ok.inj legacy')).1.symm

/-- The storage requests that suffice for every spend before Taproot. -/
def earlyRequests (sig lock : List UInt8) (witness : List (List UInt8)) : Nat :=
  max (legacyRequests sig lock) (programRequests sig witness)

/-- VerifyScript has the result of the reference rule for every spend before
Taproot. -/
theorem verifyEarly (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table tx cache src rows ctx
      (RunsZero flags ctx R.sigCode R.lockCode)) (needs : flags.witness = true → flags.p2sh = true)
    (entry : VerifyEntry p H S base R mine (k + earlyRequests R.sigCode R.lockCode R.items) u)
    (early : flags.witness = true → ¬TaprootLock flags R.lockCode)
    (numbers : verifyScriptBy flags ctx R.sigCode R.lockCode R.items =
      .error (.script .invalidNumber) → Throws p H lib S base)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have larger := entryFewer entry (le_max_right _ _)
  by_cases native : flags.witness = true ∧ ∃ version program,
      Script.witnessProgram? R.lockCode = some (version, program)
  · obtain ⟨on, version, program, some⟩ := native
    refine verifyProgram services fixed code spend witness (needs on) on larger some
      (fun first => ⟨on, program, .inl (first ▸ some)⟩)
      (fun later => ⟨later, fun active one => early on ⟨active, program, one.2.1, ?_⟩⟩) numbers
      next
    rw [some, one.1]
  by_cases nested : flags.witness = true ∧ Script.isPayToScriptHash R.lockCode = true ∧
      ∃ redeem rest version program, verifyLegacyStacks flags
        (ctx.spendChecker.signatureChecker none none)
        R.sigCode R.lockCode = .ok (redeem :: rest) ∧
          Script.witnessProgram? redeem = some (version, program)
  · obtain ⟨on, yes, redeem, rest, version, program, legacy, some⟩ := nested
    exact verifyNestedProgram services fixed code spend witness (needs on) on larger yes legacy
      some (fun first => ⟨on, program, .inr ⟨yes, redeem, rest, legacy, first ▸ some⟩⟩)
      numbers next
  exact verifyLegacy services fixed spend needs
    (entryFewer entry (le_max_left _ _))
    (fun on => Option.eq_none_iff_forall_ne_some.mpr fun found some => native ⟨on, _, _, some⟩)
    (fun on yes redeem rest legacy => Option.eq_none_iff_forall_ne_some.mpr fun found some =>
      nested ⟨on, yes, redeem, rest, _, _, legacy, some⟩) numbers next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
