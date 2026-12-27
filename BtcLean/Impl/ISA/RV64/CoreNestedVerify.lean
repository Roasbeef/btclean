import BtcLean.Impl.ISA.RV64.CoreEvalProgram
import BtcLean.Impl.ISA.RV64.CoreNestedRun
import BtcLean.Impl.ISA.RV64.CoreVerifyTwoScripts
import BtcLean.Impl.ISA.X86.NestedRules
import BtcLean.Impl.ISA.X86.WitnessNativeRules

/-!
  # VerifyScript for a nested witness program on RV64

  The locking script is a script hash, and the redeem script pushes the
  version and the program. VerifyScript runs all three scripts, finds the
  program and gives it to VerifyWitnessProgram.

  Checked claims:
  * From its entry to its return VerifyScript has the verdict and the status
    of the reference rule, for every unlocking script whose opcodes have a
    proof and every program of 2 to 40 bytes for which VerifyWitnessProgram
    has them.
  * The unlocking script need not be the canonical push, and the hash need
    not match.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (payToScriptHashScript witnessProgram_short)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus flagMasks nestedRule nested_two
  verify_nested legacyStacks_top scriptHash_empty nested_canonical)
open CoreEval
open CoreSpend hiding Linked
open BtcLean.Script (CheckContext eval verifyScriptBy verifyLegacyStacks verifyWitnessProgramBy
  pushEncoding)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {start : Memory} {table tx cache : Word} {R : VerifyCall} {mine : List (Word × Nat)}
  {k n need unlock version : Nat} {u : State} {post : State → Prop} {ctx : CheckContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {hash program redeem : List UInt8} {rest : List (List UInt8)}

/-- A redeem script that is a witness program ends with the rule for it. -/
theorem nestedEnds (fixed : VerifyFixed p H lib S base start R)
    (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags)
    (on : flags.witness = true)
    (some : Script.witnessProgram? redeem = some (version, program))
    (runs : R.sigCode = pushEncoding redeem →
      CoreWitness.ProgramRuns p H lib S base R.cell version true program R.flags R.checker
        R.witness need (verifyWitnessProgramBy flags ctx R.items version program true))
    (first : eval flags .base (ctx.spendChecker.signatureChecker none none) 0 R.sigCode [] =
      .ok (redeem :: rest)) {stack : List (List UInt8)}
    (third : eval flags .base (ctx.spendChecker.signatureChecker none none) 0 redeem rest =
      .ok stack) :
    RedeemEnds p H lib S base start R redeem stack
      (nestedRule flags ctx R.items version R.sigCode redeem program) (need + 3) := by
  obtain ⟨-, active, clean, plain⟩ := flagMasks flags
  rw [← spend.flagsArg] at active plain clean
  rw [on, ite_eq_left rfl] at active
  refine ⟨fun {_ _ _ _ _ _ _ rows _ _ _} same h held site next => ?_⟩
  refine afterNested fixed code plain clean (by rw [witnessFlag, active]; decide)
    some runs h held (fun canonical => ?_) site
    fun v done => next v ?_
  · rw [canonical] at first
    have two := nested_two some first third
    rw [← same, stackItems_length] at two
    exact List.length_eq_two.mp two
  · unfold nestedRule
    by_cases canonical : R.sigCode = pushEncoding redeem
    · simpa only [canonical, ↓reduceIte] using done
    · rw [ite_eq_right canonical] at done ⊢
      exact done

/-- VerifyScript has the result of the reference rule. Only a spend whose
verdict is the one for the program needs the run of VerifyWitnessProgram. -/
theorem verifyNested (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (on : flags.witness = true)
    (entry : VerifyEntry p H S base R mine (k + scriptRequests (need + 52) (24 * 3) n unlock) u)
    (sig : Runnable (Throws p H lib S base) .base flags ctx unlock R.sigCode [])
    (bound : ∀ stack, eval flags .base (ctx.spendChecker.signatureChecker none none) 0 R.sigCode []
      =
      .ok stack → stack.length ≤ n) (few : n ≤ 1000)
    (lock : R.lockCode = payToScriptHashScript hash) (size : hash.length = 20)
    (top : ∀ code rest, verifyLegacyStacks flags (ctx.spendChecker.signatureChecker none none)
      R.sigCode
      R.lockCode = .ok (code :: rest) → code = redeem)
    (some : Script.witnessProgram? redeem = some (version, program))
    (runs : verifyScriptBy flags ctx R.sigCode R.lockCode R.items =
        verifyWitnessProgramBy flags ctx R.items version program true →
      CoreWitness.ProgramRuns p H lib S base R.cell version true program R.flags R.checker
        R.witness need (verifyWitnessProgramBy flags ctx R.items version program true))
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have bare : Script.witnessProgram? R.lockCode = none :=
    lock ▸ Script.witnessProgram?_scriptHashScript hash
  have yes : Script.isPayToScriptHash R.lockCode = true :=
    lock ▸ Script.isPayToScriptHash_scriptHashScript size
  refine runBoth services fixed spend p2sh entry sig (fun stack done => ⟨bound stack done,
    runnable_simple (lock ▸ Spend.scriptHashScript_simple size)⟩) few
    (fun v out cap rows out' cap' rows' count done => ?_) next
  have first := done.first
  have second := done.second
  rcases List.eq_nil_or_concat rows' with rfl | ⟨init, row, rfl⟩
  · rw [lock] at second
    exact absurd second (scriptHash_empty size _)
  have stage := done.stage
  rw [List.concat_eq_append] at first second stage count
  have items : stackItems (init ++ [row]) = row.bytes :: stackItems init := by
    rw [stackItems, List.map_append, List.reverse_append]
    rfl
  rw [items] at first second
  have same : row.bytes = redeem := top _ (stackItems init) (by
    rw [legacyStacks_top first second, ite_eq_left done.top])
  have result := verify_nested (witness := R.items) p2sh on bare yes first second done.top
    (same.symm ▸ some)
  rw [result] at next
  rw [show k + (need + 52) = k + (need + 3) + 24 * 2 + 1 by omega] at stage
  refine afterProgram fixed stage done.site (fun _ => bare) fun v site h => ?_
  refine afterHash fixed h site yes fun v site h => ?_
  refine runHashWith services fixed spend h site
    (fun _ => runnable_program (same.symm ▸ some)) (by
      rw [List.length_append, List.length_singleton] at count
      omega) (fun stack third top' => ?_) next
  have direct (canonical : R.sigCode = pushEncoding row.bytes) :=
    result.trans (nested_canonical (same.symm ▸ witnessProgram_short some) canonical third top')
  rw [same] at first third direct ⊢
  exact nestedEnds fixed code spend on some (fun canonical => runs (direct canonical)) first
    third

end BtcLean.Impl.ISA.RV64.CoreScriptHash
