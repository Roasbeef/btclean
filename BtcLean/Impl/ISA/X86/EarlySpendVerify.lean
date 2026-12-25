import BtcLean.Impl.ISA.X86.BareVerify
import BtcLean.Impl.ISA.X86.NestedVerify
import BtcLean.Impl.ISA.X86.WitnessEarly

/-!
  # VerifyScript on x86-64 for every spend before Taproot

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
  * The proof covers a P2WSH spend if its witness has at most 1001 items. The
    only other spends left out are those for which the reference stops at a
    number that is too long.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (Free witnessVersion_le)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (SpendContext verifyScript verifyLegacyStacks verifyWitnessProgram)
open BtcLean.Secp256k1 (Point)

/-- If the verdict is the one of a version 0 program of 32 bytes, the proof
covers the witness: it has at most 1001 items. -/
def WitnessReach (flags : Script.Flags) (ctx : SpendContext) (sig lock : List UInt8)
    (witness : List (List UInt8)) : Prop :=
  ∀ program wrapped, program.length = 32 → verifyScript flags ctx sig lock witness =
    verifyWitnessProgram flags ctx witness 0 program wrapped → witness.length ≤ 1001

/-- The storage requests that suffice for a spend with a witness program. -/
def programRequests (sig : List UInt8) (witness : List (List UInt8)) : Nat :=
  runRequests (Witness.requests witness + 50) (23 * 3) 1000 (403 * sig.length)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs table tx cache src : Word} {R : VerifyCall} {rows : List StackRow}
  {mine : List (Word × Nat)} {k version : Nat} {u : State} {post : State → Prop}
  {ctx : SpendContext} {flags : Script.Flags} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {program redeem : List UInt8} {rest : List (List UInt8)}

/-- The unlocking script runs like the reference. -/
private theorem unlockRuns (numbers : verifyScript flags ctx R.sigCode R.lockCode R.items ≠
      .error (.script .invalidNumber)) :
    Runnable .base flags ctx (403 * R.sigCode.length) R.sigCode [] :=
  runnable_all everyRuns fun bad => numbers (verify_firstError bad)

/-- It leaves at most 1000 elements. -/
private theorem unlockBound {sig : List UInt8} (stack : List (List UInt8))
    (ran : Script.eval flags .base (ctx.signatureChecker none none) 0 sig [] = .ok stack) :
    stack.length ≤ 1000 := Script.Interpreter.eval_stackCount_le (by simp) ran

/-- VerifyScript has the result of the reference rule if the locking script is
a witness program that does not follow the Taproot rules. -/
theorem verifyProgram (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (witness : Witness.WitnessSpend p H S base R table tx cache src rows ctx)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (entry : VerifyEntry p H S base fs R mine (k + programRequests R.sigCode R.items) u)
    (some : Script.witnessProgram? R.lockCode = some (version, program))
    (early : version ≠ 0 → Free flags version program false)
    (reach : WitnessReach flags ctx R.sigCode R.lockCode R.items)
    (numbers : verifyScript flags ctx R.sigCode R.lockCode R.items ≠
      .error (.script .invalidNumber))
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  exact verifyNative (need := Witness.requests R.items) services fixed code spend p2sh on
    (entryFewer entry (by unfold programRequests runRequests; omega)) (unlockRuns numbers)
    unlockBound le_rfl some (fun whole => Witness.runs_early services spend witness
      (witnessVersion_le some) early (fun zero size => reach _ _ size (zero ▸ whole))
      (whole ▸ numbers)) next

/-- VerifyScript has the result of the reference rule if the redeem script of
a script hash is a witness program. -/
theorem verifyNestedProgram (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (witness : Witness.WitnessSpend p H S base R table tx cache src rows ctx)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (entry : VerifyEntry p H S base fs R mine (k + programRequests R.sigCode R.items) u)
    (yes : Script.isPayToScriptHash R.lockCode = true)
    (legacy : verifyLegacyStacks flags (ctx.signatureChecker none none) R.sigCode R.lockCode =
      .ok (redeem :: rest))
    (some : Script.witnessProgram? redeem = some (version, program))
    (reach : WitnessReach flags ctx R.sigCode R.lockCode R.items)
    (numbers : verifyScript flags ctx R.sigCode R.lockCode R.items ≠
      .error (.script .invalidNumber))
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨hash, size, lock⟩ := scriptHash_form yes
  refine verifyNested (need := Witness.requests R.items) services fixed code spend p2sh on entry
    (unlockRuns numbers) unlockBound le_rfl lock size (fun code rest' legacy' => ?_) some
    (fun whole => Witness.runs_early services spend witness (witnessVersion_le some)
      (fun later => ⟨later, fun _ bad => by cases bad.2.2⟩)
      (fun zero size => reach _ _ size (zero ▸ whole)) (whole ▸ numbers)) next
  rw [legacy] at legacy'
  exact (List.cons.inj (Except.ok.inj legacy')).1.symm

/-- The storage requests that suffice for every spend before Taproot. -/
def earlyRequests (sig lock : List UInt8) (witness : List (List UInt8)) : Nat :=
  max (legacyRequests sig lock) (programRequests sig witness)

/-- A spend of this locking script follows the Taproot rules: the script is a
version 1 program of 32 bytes. -/
def TaprootLock (flags : Script.Flags) (lock : List UInt8) : Prop :=
  flags.taproot = true ∧ ∃ program : List UInt8, program.length = 32 ∧
    Script.witnessProgram? lock = some (1, program)

/-- VerifyScript has the result of the reference rule for every spend before
Taproot. -/
theorem verifyEarly (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (witness : Witness.WitnessSpend p H S base R table tx cache src rows ctx)
    (needs : flags.witness = true → flags.p2sh = true)
    (entry : VerifyEntry p H S base fs R mine (k + earlyRequests R.sigCode R.lockCode R.items) u)
    (early : flags.witness = true → ¬TaprootLock flags R.lockCode)
    (reach : WitnessReach flags ctx R.sigCode R.lockCode R.items)
    (numbers : verifyScript flags ctx R.sigCode R.lockCode R.items ≠
      .error (.script .invalidNumber))
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have larger := entryFewer entry (le_max_right _ _)
  by_cases native : flags.witness = true ∧ ∃ version program,
      Script.witnessProgram? R.lockCode = some (version, program)
  · obtain ⟨on, version, program, some⟩ := native
    refine verifyProgram services fixed code spend witness (needs on) on larger some
      (fun later => ⟨later, fun active one => early on ⟨active, program, one.2.1, ?_⟩⟩) reach
      numbers next
    rw [some, one.1]
  by_cases nested : flags.witness = true ∧ Script.isPayToScriptHash R.lockCode = true ∧
      ∃ redeem rest version program, verifyLegacyStacks flags (ctx.signatureChecker none none)
        R.sigCode R.lockCode = .ok (redeem :: rest) ∧
          Script.witnessProgram? redeem = some (version, program)
  · obtain ⟨on, yes, redeem, rest, version, program, legacy, some⟩ := nested
    exact verifyNestedProgram services fixed code spend witness (needs on) on larger yes legacy
      some reach numbers next
  exact verifyLegacy services fixed spend needs (entryFewer entry (le_max_left _ _))
    (fun on => Option.eq_none_iff_forall_ne_some.mpr fun found some => native ⟨on, _, _, some⟩)
    (fun on yes redeem rest legacy => Option.eq_none_iff_forall_ne_some.mpr fun found some =>
      nested ⟨on, yes, redeem, rest, _, _, legacy, some⟩) numbers next

end BtcLean.Impl.ISA.X86.ScriptHash
