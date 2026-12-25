import BtcLean.Impl.ISA.X86.BareVerify
import BtcLean.Impl.ISA.X86.NestedVerify
import BtcLean.Impl.ISA.X86.WitnessEvery

/-!
  # VerifyScript on x86-64 for every spend before Taproot

  The witness programs of such a spend have version 0. All scripts may use
  every opcode, and every hash and signature may be wrong.

  Checked claims:
  * `verifyZero`: VerifyScript has the verdict and the status of the reference
    rule for every locking script that is a version 0 program.
  * `verifyNestedZero`: so it has if the redeem script is such a program.
  * The proof covers a P2WSH spend if its witness has at most 1001 items and
    its script at most 10000 bytes. The only other spends left out are those
    for which the reference stops at a number that is too long.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (witnessProgram_zero)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (SpendContext verifyScript verifyLegacyStacks verifyWitnessProgram)
open BtcLean.Secp256k1 (Point)

/-- If the verdict is the one of a program of 32 bytes, the proof covers the
witness. -/
def WitnessReach (flags : Script.Flags) (ctx : SpendContext) (sig lock : List UInt8)
    (witness : List (List UInt8)) : Prop :=
  ∀ program wrapped, program.length = 32 → verifyScript flags ctx sig lock witness =
    verifyWitnessProgram flags ctx witness 0 program wrapped → Witness.InReach witness

/-- The storage requests that suffice for a spend with a version 0 program. -/
def zeroRequests (sig : List UInt8) (witness : List (List UInt8)) : Nat :=
  runRequests (Witness.requests witness + 50) (23 * 3) 1000 (403 * sig.length)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs table tx cache src : Word} {R : VerifyCall} {rows : List StackRow}
  {mine : List (Word × Nat)} {k : Nat} {u : State} {post : State → Prop} {ctx : SpendContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64}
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
a witness program of version 0. -/
theorem verifyZero (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (witness : Witness.WitnessSpend p H S base R table tx cache src rows ctx)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (entry : VerifyEntry p H S base fs R mine (k + zeroRequests R.sigCode R.items) u)
    (some : Script.witnessProgram? R.lockCode = some (0, program))
    (reach : WitnessReach flags ctx R.sigCode R.lockCode R.items)
    (numbers : verifyScript flags ctx R.sigCode R.lockCode R.items ≠
      .error (.script .invalidNumber))
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨lock, low, high⟩ := witnessProgram_zero some
  exact verifyNative (need := Witness.requests R.items) services fixed code spend p2sh on
    (entryFewer entry (by unfold zeroRequests runRequests; omega)) (unlockRuns numbers)
    unlockBound le_rfl lock low high (fun whole => Witness.runs_zero services spend witness
      (fun size => reach _ _ size whole) (whole ▸ numbers)) next

/-- VerifyScript has the result of the reference rule if the redeem script of
a script hash is a witness program of version 0. -/
theorem verifyNestedZero (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (witness : Witness.WitnessSpend p H S base R table tx cache src rows ctx)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (entry : VerifyEntry p H S base fs R mine (k + zeroRequests R.sigCode R.items) u)
    (yes : Script.isPayToScriptHash R.lockCode = true)
    (legacy : verifyLegacyStacks flags (ctx.signatureChecker none none) R.sigCode R.lockCode =
      .ok (redeem :: rest)) (some : Script.witnessProgram? redeem = some (0, program))
    (reach : WitnessReach flags ctx R.sigCode R.lockCode R.items)
    (numbers : verifyScript flags ctx R.sigCode R.lockCode R.items ≠
      .error (.script .invalidNumber))
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨hash, size, lock⟩ := scriptHash_form yes
  obtain ⟨form, low, high⟩ := witnessProgram_zero some
  refine verifyNested (need := Witness.requests R.items) services fixed code spend p2sh on entry
    (unlockRuns numbers) unlockBound le_rfl lock size (fun code rest' legacy' => ?_) low high
    (fun whole => Witness.runs_zero services spend witness (fun size => reach _ _ size whole)
      (whole ▸ numbers)) next
  rw [legacy] at legacy'
  exact (List.cons.inj (Except.ok.inj legacy')).1.symm.trans form

/-- The storage requests that suffice for every spend before Taproot. -/
def earlyRequests (sig lock : List UInt8) (witness : List (List UInt8)) : Nat :=
  max (legacyRequests sig lock) (zeroRequests sig witness)

/-- All witness programs that the rule for this spend looks at have
version 0. -/
def OnlyZero (flags : Script.Flags) (ctx : SpendContext) (sig lock : List UInt8) : Prop :=
  (∀ version program, Script.witnessProgram? lock = some (version, program) → version = 0) ∧
    (Script.isPayToScriptHash lock = true → ∀ code rest version program,
      verifyLegacyStacks flags (ctx.signatureChecker none none) sig lock = .ok (code :: rest) →
      Script.witnessProgram? code = some (version, program) → version = 0)

/-- VerifyScript has the result of the reference rule for every spend before
Taproot. -/
theorem verifyEarly (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (witness : Witness.WitnessSpend p H S base R table tx cache src rows ctx)
    (needs : flags.witness = true → flags.p2sh = true)
    (entry : VerifyEntry p H S base fs R mine (k + earlyRequests R.sigCode R.lockCode R.items) u)
    (early : flags.witness = true → OnlyZero flags ctx R.sigCode R.lockCode)
    (reach : WitnessReach flags ctx R.sigCode R.lockCode R.items)
    (numbers : verifyScript flags ctx R.sigCode R.lockCode R.items ≠
      .error (.script .invalidNumber))
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have zero := entryFewer entry (le_max_right _ _)
  by_cases native : flags.witness = true ∧ ∃ program,
      Script.witnessProgram? R.lockCode = some (0, program)
  · obtain ⟨on, program, some⟩ := native
    exact verifyZero services fixed code spend witness (needs on) on zero some reach numbers next
  by_cases nested : flags.witness = true ∧ Script.isPayToScriptHash R.lockCode = true ∧
      ∃ redeem rest program, verifyLegacyStacks flags (ctx.signatureChecker none none) R.sigCode
        R.lockCode = .ok (redeem :: rest) ∧ Script.witnessProgram? redeem = some (0, program)
  · obtain ⟨on, yes, redeem, rest, program, legacy, some⟩ := nested
    exact verifyNestedZero services fixed code spend witness (needs on) on zero yes legacy some
      reach numbers next
  refine verifyLegacy services fixed spend needs (entryFewer entry (le_max_left _ _))
    (fun on => ?_) (fun on yes redeem rest legacy => ?_) numbers next
  · refine Option.eq_none_iff_forall_ne_some.mpr fun found some => native ⟨on, found.2, ?_⟩
    rw [some, ← (early on).1 _ _ some]
  · refine Option.eq_none_iff_forall_ne_some.mpr fun found some =>
      nested ⟨on, yes, redeem, rest, found.2, legacy, ?_⟩
    rw [some, ← (early on).2 yes _ _ _ _ legacy some]

end BtcLean.Impl.ISA.X86.ScriptHash
