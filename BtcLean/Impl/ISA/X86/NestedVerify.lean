import BtcLean.Impl.ISA.X86.NestedRules
import BtcLean.Impl.ISA.X86.NestedRun
import BtcLean.Impl.ISA.X86.ScriptHashRedeem
import BtcLean.Impl.ISA.X86.ScriptHashRules
import BtcLean.Impl.ISA.X86.VerifyTwoScripts
import BtcLean.Impl.ISA.X86.WitnessNative

/-!
  # VerifyScript for a nested witness program on x86-64

  The locking script is a script hash, and the redeem script is OP_0 and a
  push of the program. VerifyScript runs all three scripts, finds the program
  and gives it to VerifyWitnessProgram.

  Checked claims:
  * From its entry to its return VerifyScript has the verdict and the status
    of the reference rule, for every unlocking script that EvalScript runs
    like the reference and every program of 2 to 40 bytes for which
    VerifyWitnessProgram has them.
  * The unlocking script need not be the canonical push, and the hash need
    not match.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (payToScriptHashScript versionZeroScript witnessProgram_versionZero)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (SpendContext eval verifyScript verifyLegacyStacks verifyWitnessProgram
  pushEncoding)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {start : Memory} {fs table tx cache : Word} {R : VerifyCall} {mine : List (Word × Nat)}
  {k n need first : Nat} {u : State} {post : State → Prop} {ctx : SpendContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {hash program : List UInt8} {rest : List (List UInt8)}

/-- A redeem script that is a witness program of version 0 ends with the rule
for it. -/
theorem nestedEnds (fixed : VerifyFixed p H lib S base start fs R)
    (linked : Witness.Linked p base) (spend : VerifySpend p H S base R table tx cache ctx flags)
    (on : flags.witness = true) (low : 2 ≤ program.length) (high : program.length ≤ 40)
    (runs : R.sigCode = pushEncoding (versionZeroScript program) →
      Witness.ProgramRuns p H lib S base fs program R.flags R.checker R.witness need
        (verifyWitnessProgram flags ctx R.items 0 program true))
    (first : eval flags .base (ctx.signatureChecker none none) 0 R.sigCode [] =
      .ok (versionZeroScript program :: rest)) {stack : List (List UInt8)}
    (third : eval flags .base (ctx.signatureChecker none none) 0 (versionZeroScript program)
      rest = .ok stack) :
    RedeemEnds p H lib S base start fs R (versionZeroScript program) stack
      (nestedRule flags ctx R.items R.sigCode (versionZeroScript program) program) (need + 3) := by
  obtain ⟨-, active, clean, plain⟩ := flagMasks flags
  have wide := flagsWord flags
  rw [← spend.flagsArg] at active plain clean wide
  rw [on, ite_eq_left rfl] at active
  refine ⟨fun {_ _ _ _ _ _ _ rows _ _ _} same h held site r13 r3 r14 next => ?_⟩
  refine afterNested fixed linked wide plain clean (by rw [witnessFlag, active]; decide)
    (witnessProgram_versionZero low high) runs h held (fun canonical => ?_)
    { pc := site.1.1
      tls := site.1.2.1
      direction := site.1.2.2.1
      top := site.1.2.2.2.1
      frame := site.1.2.2.2.2.1
      err := site.1.2.2.2.2.2
      low := site.2
      stack := r13
      last := r3
      copy := r14 } fun v done => next v ?_
  · rw [canonical] at first
    have two := nested_two high first third
    rw [← same, stackItems_length] at two
    exact List.length_eq_two.mp two
  · unfold nestedRule
    by_cases canonical : R.sigCode = pushEncoding (versionZeroScript program)
    · simpa only [canonical, ↓reduceIte] using done
    · rw [ite_eq_right canonical] at done ⊢
      exact done

/-- VerifyScript has the result of the reference rule. Only a spend whose
verdict is the one for the program needs the run of VerifyWitnessProgram. -/
theorem verifyNested (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (linked : Witness.Linked p base)
    (spend : VerifySpend p H S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (on : flags.witness = true)
    (entry : VerifyEntry p H S base fs R mine (k + runRequests (need + 50) (23 * 3) n first) u)
    (unlock : Runnable .base flags ctx first R.sigCode [])
    (bound : ∀ stack, eval flags .base (ctx.signatureChecker none none) 0 R.sigCode [] =
      .ok stack → stack.length ≤ n) (few : n ≤ 1000)
    (lock : R.lockCode = payToScriptHashScript hash) (size : hash.length = 20)
    (redeem : ∀ code rest, verifyLegacyStacks flags (ctx.signatureChecker none none) R.sigCode
      R.lockCode = .ok (code :: rest) → code = versionZeroScript program)
    (low : 2 ≤ program.length) (high : program.length ≤ 40)
    (runs : verifyScript flags ctx R.sigCode R.lockCode R.items =
        verifyWitnessProgram flags ctx R.items 0 program true →
      Witness.ProgramRuns p H lib S base fs program R.flags R.checker R.witness need
        (verifyWitnessProgram flags ctx R.items 0 program true))
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have bare : Script.witnessProgram? R.lockCode = none :=
    lock ▸ Script.witnessProgram?_scriptHashScript hash
  have yes : Script.isPayToScriptHash R.lockCode = true :=
    lock ▸ Script.isPayToScriptHash_scriptHashScript size
  refine runBoth services fixed spend p2sh entry unlock bound few
    (fun _ _ => runnable_simple (lock ▸ Spend.scriptHashScript_simple size))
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
  have same : row.bytes = versionZeroScript program := redeem _ (stackItems init) (by
    rw [legacyStacks_top first second, ite_eq_left done.top])
  have result := verify_nested (witness := R.items) p2sh on bare yes first second done.top
    (same ▸ witnessProgram_versionZero low high)
  rw [result] at next
  rw [show k + (need + 50) = k + (need + 3) + 23 * 2 + 1 by omega] at stage
  refine afterProgram fixed stage done.site (fun _ => bare) fun v site h => ?_
  refine afterHash fixed h site yes fun v site h => ?_
  refine runHashWith services fixed spend h site (fun _ =>
    runnable_simple (same ▸ versionZero_simple high)) (by
    rw [List.length_append, List.length_singleton] at count
    omega) (fun stack third top => ?_) next
  have direct (canonical : R.sigCode = pushEncoding row.bytes) :=
    result.trans (nested_canonical (same ▸ versionZero_short high) canonical third top)
  rw [same] at first third direct ⊢
  exact nestedEnds fixed linked spend on low high (fun canonical => runs (direct canonical)) first
    third

end BtcLean.Impl.ISA.X86.ScriptHash
