import BtcLean.Impl.ISA.RV64.CoreEarlySpendAgree
import BtcLean.Impl.ISA.RV64.CoreTaprootAgree
import BtcLean.Impl.ISA.RV64.CoreTaprootSupplies

/-!
  # Bitcoin Core on RV64 agrees with the Script rule for every spend

  A native version 1 program of 32 bytes under the TAPROOT flag follows the Taproot rules.
  `verifyEarly` covers all other spends. This file adds the Taproot spends.

  Checked claims:
  * `verifyTaproot`: VerifyScript has the verdict and the status of the reference rule for
    every Taproot spend, by the key path and by the script path.
  * `agree_every`: VerifyScript returns the judgment of `scriptCheck` for every spend.
  * `accept_every`: it accepts every spend that `scriptCheck` accepts.

  Limits: a witness has at most 2304 items of at most 32,768 bytes each. In `agree_every` the
  witness of a spend before Taproot has at most 1101 items. A valid P2WSH witness has fewer, so
  `accept_every` does not need this.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (EarlySpend TapNumbers TaprootLock WitnessReach inputSpend
  verifyScript_valid)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (SpendContext scriptCheck verifyScript)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open CoreEval
open CoreSpend hiding Linked

/-- The storage requests that suffice for a Taproot spend. -/
def taprootRequests (sig : List UInt8) (witness : List (List UInt8)) : Nat :=
  scriptRequests (tapscriptNeed 402 32768 + witness.length + 1) (24 * 2) 1000 (403 * sig.length)

/-- The storage requests that suffice for every spend. -/
def everyRequests (sig lock : List UInt8) (witness : List (List UInt8)) : Nat :=
  max (earlyRequests sig lock witness) (taprootRequests sig witness)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {table tx cache image src : Word} {R : VerifyCall} {rows : List StackRow}
  {mine : List (Word × Nat)} {k i : Nat} {u : State} {post : State → Prop}
  {ctx : SpendContext} {flags : Script.Flags} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {program : List UInt8} {P : SchnorrPlaces}
  {input : TxIn} {out : TxOut} {coins : List Coin} {tx' : Tx} {coin : Coin}

/-- VerifyScript has the result of the reference rule for a Taproot output. -/
theorem verifyTaproot (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (witness : CoreWitness.WitnessSpend p H S base R table tx cache src rows ctx)
    (tap : CoreTaproot.Supplies p H lib S base encode R.checker P ctx input out)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (entry : VerifyEntry p H S base R mine (k + taprootRequests R.sigCode R.items) u)
    (some : Script.witnessProgram? R.lockCode = some (1, program)) (size : program.length = 32)
    (leaf : ¬TapNumbers flags ctx R.items program → Throws p H lib S base)
    (numbers : verifyScript flags ctx R.sigCode R.lockCode R.items =
      .error (.script .invalidNumber) → Throws p H lib S base)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u :=
  verifyNative (need := tapscriptNeed 402 32768 + R.items.length) services fixed code spend p2sh
    on entry (unlockRuns numbers) unlockBound le_rfl some (fun _ => by
      have runs : CoreTaproot.Runs p H lib S base R.cell program
          (X86.Eval.Consensus.argument flags) P.this R.witness
          (tapscriptNeed 402 32768 + rows.length) _ :=
        CoreTaproot.runs_taproot services.sha tap.order tap.cover services.faithful tap.spend
          tap.tools tap.linked witness.input size (CoreTaproot.leafRuns_every services tap.cover
            tap.spend (tap.same ▸ spend.timelock) (witness.items ▸ leaf))
      rw [witness.items, witness.count, tap.same, ← spend.flagsArg] at runs
      exact fun {_ _ _ _ _} => CoreTaproot.Runs.native runs) next

/-- The two theorems below, given that the proof covers the witness. -/
private theorem verifyEvery (throws : Throws p H lib S base)
    (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H S base R table image cache (inputSpend coins i tx') flags)
    (witness : CoreWitness.WitnessSpend p H S base R table image cache src rows
      (inputSpend coins i tx')) (needs : flags.witness = true → flags.p2sh = true)
    (at_ : VerifyInput R coins i tx' input coin)
    (entry : VerifyEntry p H S base R mine
      (k + everyRequests R.sigCode R.lockCode R.items) u)
    (reach : ¬(flags.witness = true ∧ TaprootLock flags coin.output.scriptPubKey.code.val) →
      WitnessReach flags (inputSpend coins i tx') R.sigCode R.lockCode R.items)
    (tap : ∀ program, flags.witness = true ∧ flags.taproot = true → program.length = 32 →
      Script.witnessProgram? coin.output.scriptPubKey.code.val = some (1, program) →
        ∃ P input out, CoreTaproot.Supplies p H lib S base encode R.checker P
          (inputSpend coins i tx') input out)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if scriptCheck flags coins i tx' then 1 else 0)
        (spendStatus (verifyScript flags (inputSpend coins i tx') R.sigCode R.lockCode R.items))
        v → Served p lib post v) : Served p lib post u := by
  rw [← at_.value] at next
  by_cases lock : flags.witness = true ∧ TaprootLock flags coin.output.scriptPubKey.code.val
  · obtain ⟨on, active, program, size, some⟩ := lock
    obtain ⟨P, input', out, supplies⟩ := tap program ⟨on, active⟩ size some
    rw [← at_.lock] at some
    exact verifyTaproot services fixed code spend witness supplies (needs on) on
      (entryFewer entry (le_max_right _ _)) some size (fun _ => throws) (fun _ => throws) next
  · exact verifyEarly services fixed code spend witness needs (entryFewer entry (le_max_left _ _))
      (fun on active => lock ⟨on, at_.lock ▸ active⟩) (reach lock) (fun _ => throws) next

/-- Bitcoin Core on RV64 agrees with the Script rule for every spend. The premise `few` is
only about spends before Taproot, and the premise `tap` only about Taproot outputs. -/
theorem agree_every (throws : Throws p H lib S base)
    (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H S base R table image cache (inputSpend coins i tx') flags)
    (witness : CoreWitness.WitnessSpend p H S base R table image cache src rows
      (inputSpend coins i tx')) (needs : flags.witness = true → flags.p2sh = true)
    (at_ : VerifyInput R coins i tx' input coin)
    (entry : VerifyEntry p H S base R mine
      (k + everyRequests R.sigCode R.lockCode R.items) u)
    (few : ¬(flags.witness = true ∧ TaprootLock flags coin.output.scriptPubKey.code.val) →
      (tx'.inputWitness i).length ≤ 1101)
    (tap : ∀ program, flags.witness = true ∧ flags.taproot = true → program.length = 32 →
      Script.witnessProgram? coin.output.scriptPubKey.code.val = some (1, program) →
        ∃ P input out, CoreTaproot.Supplies p H lib S base encode R.checker P
          (inputSpend coins i tx') input out)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if scriptCheck flags coins i tx' then 1 else 0)
        (spendStatus (verifyScript flags (inputSpend coins i tx') R.sigCode R.lockCode R.items))
        v → Served p lib post v) : Served p lib post u :=
  verifyEvery throws services fixed code spend witness needs at_ entry
    (fun early _ _ _ _ => at_.items ▸ few early) tap next

/-- Bitcoin Core on RV64 accepts every valid spend. -/
theorem accept_every (throws : Throws p H lib S base)
    (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H S base R table image cache (inputSpend coins i tx') flags)
    (witness : CoreWitness.WitnessSpend p H S base R table image cache src rows
      (inputSpend coins i tx')) (needs : flags.witness = true → flags.p2sh = true)
    (at_ : VerifyInput R coins i tx' input coin)
    (entry : VerifyEntry p H S base R mine
      (k + everyRequests R.sigCode R.lockCode R.items) u)
    (tap : ∀ program, flags.witness = true ∧ flags.taproot = true → program.length = 32 →
      Script.witnessProgram? coin.output.scriptPubKey.code.val = some (1, program) →
        ∃ P input out, CoreTaproot.Supplies p H lib S base encode R.checker P
          (inputSpend coins i tx') input out)
    (valid : scriptCheck flags coins i tx' = true)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  have fine := verifyScript_valid at_.ordered at_.selected at_.spent valid
  refine verifyEvery throws services fixed code spend witness needs at_ entry
    (fun early => ?_) tap fun v done => next v ?_
  · rw [at_.sig, at_.lock, at_.items]
    exact (EarlySpend.valid needs (fun on active => early ⟨on, active⟩) fine).reach
  · rwa [at_.sig, at_.lock, at_.items, fine, valid, ite_eq_left rfl] at done

end BtcLean.Impl.ISA.RV64.CoreScriptHash
