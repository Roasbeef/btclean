import BtcLean.Impl.ISA.RV64.CoreEarlySpendAgree
import BtcLean.Impl.ISA.RV64.CoreTaprootAgree
import BtcLean.Impl.ISA.RV64.CoreTaprootSupplies

/-!
  # Bitcoin Core on RV64 agrees with the Script rule for every spend

  A native version 1 program of 32 bytes under the TAPROOT flag follows the Taproot rules.
  `verifyEarly` covers all other spends. This file adds the Taproot spends.

  Checked claims:
  * `verifyTaprootBy`: VerifyScript has the verdict and the status of the reference rule for
    every Taproot spend, by the key path and by the script path.
  * `agree_every`: VerifyScript returns the judgment of `cachedCheck` for every spend. The
    checker belongs to the generic class or to the class with the signature cache. Without a
    cache `cachedCheck` is `scriptCheck`.
  * `accept_every`: it accepts every spend that `cachedCheck` accepts.

  Limits: a witness has at most 4,000,000 items of at most 4,000,000 bytes each. By
  `WitnessFits.of_weight` this holds for every transaction in a block within the weight limit.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (RunsZero TapNumbers TaprootLock verifyScript_valid)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (CheckContext cachedCheck inputCheck verifyScriptBy)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open CoreEval
open CoreSpend hiding Linked

/-- The storage requests that suffice for a Taproot spend. -/
def taprootRequests (sig : List UInt8) (witness : List (List UInt8)) : Nat :=
  scriptRequests (tapscriptNeed 402 (longest witness) + witnessUnits witness + 1) (24 * 2) 1000
    (403 * sig.length)

/-- The storage requests that suffice for every spend. A spend before Taproot
does not ask for the ones of a tapscript. -/
noncomputable def everyRequests (flags : Script.Flags) (sig lock : List UInt8)
    (witness : List (List UInt8)) : Nat :=
  open Classical in
  if flags.witness = true ∧ TaprootLock flags lock then taprootRequests sig witness
  else earlyRequests sig lock witness

variable {seen : Option Script.SignatureCache} {p : Permissions} {H : Heap (Data p)} {lib : Library}
  {S : Word × Nat} {base : Memory}
  {table tx cache image src : Word} {R : VerifyCall} {rows : List StackRow}
  {mine : List (Word × Nat)} {k i : Nat} {u : State} {post : State → Prop}
  {ctx : CheckContext} {flags : Script.Flags} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {program : List UInt8} {zero : Prop}
  {input : TxIn} {coins : List Coin} {tx' : Tx} {coin : Coin}

/-- VerifyScript has the result of the reference rule for a Taproot output. -/
theorem verifyTaprootBy (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table tx cache src rows ctx zero)
    (tap : R.items ≠ [] → ∃ P input out,
      CoreTaproot.Supplies p H lib S base encode R.checker P ctx input out)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (entry : VerifyEntry p H S base R mine (k + taprootRequests R.sigCode R.items) u)
    (some : Script.witnessProgram? R.lockCode = some (1, program)) (size : program.length = 32)
    (leaf : ¬TapNumbers flags ctx R.items program → Throws p H lib S base)
    (numbers : verifyScriptBy flags ctx R.sigCode R.lockCode R.items =
      .error (.script .invalidNumber) → Throws p H lib S base)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u :=
  verifyNative (need := tapscriptNeed 402 (longest R.items) + witnessUnits R.items) services fixed
    code spend p2sh on entry (unlockRuns numbers) unlockBound le_rfl some (fun _ => by
      rcases eq_or_ne R.items [] with empty | empty
      · obtain rfl : rows = [] := List.map_eq_nil_iff.mp (witness.items.trans empty)
        have runs : CoreTaproot.Runs p H lib S base R.cell program
            (X86.Eval.Consensus.argument flags) R.checker R.witness 0
            (Script.verifyWitnessProgramBy flags ctx [] 1 program false) :=
          CoreTaproot.runs_empty services.sha witness.input size
        rw [← empty, ← spend.flagsArg] at runs
        exact fun {_ _ _ _ _} => CoreTaproot.Runs.native
          (CoreTaproot.Runs.more runs (Nat.zero_le _))
      · obtain ⟨P, input, out, tap⟩ := tap empty
        have runs : CoreTaproot.Runs p H lib S base R.cell program
            (X86.Eval.Consensus.argument flags) P.this R.witness
            (tapscriptNeed 402 (longest (rows.map StackRow.bytes)) + stackUnits rows) _ :=
          CoreTaproot.runs_taproot services.sha tap.order tap.cover services.faithful tap.spend
            tap.tools tap.linked witness.input size (CoreTaproot.leafRuns_every services tap.cover
              tap.spend (tap.same ▸ spend.timelock) (witness.items ▸ leaf))
        rw [stackUnits_items, witness.items, tap.same, ← spend.flagsArg] at runs
        exact fun {_ _ _ _ _} => CoreTaproot.Runs.native runs) next

/-- Bitcoin Core on RV64 agrees with the Script rule for every spend. The premise `tap` is
only about Taproot outputs with a witness that is not empty. -/
theorem agree_every (throws : Throws p H lib S base)
    (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx') flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx') (RunsZero flags (inputCheck seen coins i tx') R.sigCode
        R.lockCode))
    (needs : flags.witness = true → flags.p2sh = true)
    (at_ : VerifyInput R coins i tx' input coin)
    (entry : VerifyEntry p H S base R mine
      (k + everyRequests flags R.sigCode R.lockCode R.items) u)
    (tap : ∀ program, flags.witness = true ∧ flags.taproot = true → program.length = 32 →
      Script.witnessProgram? coin.output.scriptPubKey.code.val = some (1, program) →
      tx'.inputWitness i ≠ [] →
        ∃ P input out, CoreTaproot.Supplies p H lib S base encode R.checker P
          (inputCheck seen coins i tx') input out)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx' then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx') R.sigCode R.lockCode
          R.items))
        v → Served p lib post v) : Served p lib post u := by
  unfold everyRequests at entry
  rw [at_.lock] at entry
  split_ifs at entry with lock
  · obtain ⟨on, active, program, size, some⟩ := lock
    have supplies := tap program ⟨on, active⟩ size some
    rw [← at_.lock] at some
    rw [← at_.items] at supplies
    rw [← at_.value] at next
    exact verifyTaprootBy services fixed code spend witness supplies (needs on) on
      entry some size (fun _ => throws) (fun _ => throws) next
  · rw [← at_.lock] at entry
    exact agree_beforeTaproot_every throws services fixed code spend witness needs at_
      entry (fun on active => lock ⟨on, active⟩) next

/-- Bitcoin Core on RV64 accepts every valid spend. -/
theorem accept_every (throws : Throws p H lib S base)
    (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx') flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx') (RunsZero flags (inputCheck seen coins i tx') R.sigCode
        R.lockCode))
    (needs : flags.witness = true → flags.p2sh = true)
    (at_ : VerifyInput R coins i tx' input coin)
    (entry : VerifyEntry p H S base R mine
      (k + everyRequests flags R.sigCode R.lockCode R.items) u)
    (tap : ∀ program, flags.witness = true ∧ flags.taproot = true → program.length = 32 →
      Script.witnessProgram? coin.output.scriptPubKey.code.val = some (1, program) →
      tx'.inputWitness i ≠ [] →
        ∃ P input out, CoreTaproot.Supplies p H lib S base encode R.checker P
          (inputCheck seen coins i tx') input out)
    (valid : cachedCheck seen flags coins i tx' = true)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  refine agree_every throws services fixed code spend witness needs at_ entry tap fun v done =>
    next v ?_
  rwa [at_.sig, at_.lock, at_.items, verifyScript_valid at_.ordered at_.selected at_.spent valid,
    valid, ite_eq_left rfl] at done

end BtcLean.Impl.ISA.RV64.CoreScriptHash
