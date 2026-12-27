import BtcLean.Impl.ISA.RV64.CoreScriptHashAgree
import BtcLean.Impl.ISA.RV64.CoreTaprootRuns
import BtcLean.Impl.ISA.RV64.CoreWitnessNative
import BtcLean.Impl.ISA.Spend.TaprootRules

/-!
  # P2TR on Bitcoin Core for RV64

  The run of VerifyScript from its entry to its return is compared with
  `scriptCheck` for an output with a version 1 program of 32 bytes, with the
  P2SH and the witness rule on.

  Checked claims:
  * `agree_taproot`: the return value is one exactly if `scriptCheck` accepts,
    and the status word is the code of the reference error. This holds for the
    key path, for the script path and without the TAPROOT flag. The runs of the
    tapscripts in EvalScript are a premise.
  * `agree_taproot_every`: the same without this premise. The general script
    loop runs the tapscript. The machine reports a number that is too long
    with an exception, so the assumption about the C++ runtime is one here.
  * `agree_taproot_loop`: the same without this assumption when the tapscript
    makes no number too long.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (SimpleScript TapNumbers versionOneScript
  eval_simple_length witnessProgram_versionOne)
open BtcLean.Impl.ISA.X86.ScriptHash (spendStatus)
open BtcLean.Script (SpendError cachedCheck inputCheck verifyScriptBy)
open BtcLean.Secp256k1 (Point)
open CoreEval
open CoreSpend hiding Linked
open CoreTaproot (Committing LeafRuns Runs leafRuns_every leafRuns_loop)
open CoreTapscript (TapLinked)

variable {seen : Option Script.SignatureCache} {p : Permissions} {H : Heap (Data p)} {lib : Library}
  {S : Word × Nat} {base : Memory}
  {table cache image src cell checker vec word : Word} {R : VerifyCall} {rows : List StackRow}
  {mine : List (Word × Nat)} {k n need cost : Nat} {u : State} {post : State → Prop}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {P : SchnorrPlaces}
  {out : TxOut} {program : List UInt8} {verdict : Except SpendError Unit}

/-- A result for version 1 is one for the call in VerifyScript. -/
theorem _root_.BtcLean.Impl.ISA.RV64.CoreTaproot.Runs.native
    (h : Runs p H lib S base cell program word checker vec need verdict) :
    CoreWitness.ProgramRuns p H lib S base cell 1 false program word checker vec need verdict := by
  intro C mine k u post cell' hash flags' checker' setting entry nested next
  refine h cell' hash flags' checker' setting ⟨?_, entry.versionArg, nested⟩
    fun v done => next v _ (fun _ _ => rfl) done
  exact { entry with
    link := entry.link
    top := entry.top
    saved := fun j mem => by
      have other : j ≠ 11 := by
        rintro rfl
        revert mem
        decide
      simpa [Btcd.RiscV.put_apply, other] using entry.saved j mem
    witnessArg := entry.witnessArg
    versionArg := rfl
    programArg := entry.programArg
    flagsArg := entry.flagsArg
    checkerArg := entry.checkerArg
    errArg := entry.errArg }

/-- Bitcoin Core on RV64 agrees with the Script rule for every P2TR output,
every witness and every simple unlocking script, given that each tapscript that
the witness reveals has its run from the call of EvalScript. -/
theorem agree_taproot (services : Services p H lib S base encode pair)
    (order : lib.Covers (Compare.library p)) (cover : lib.Covers (XOnly.library p encode))
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (main : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (spend : CoreTaproot.Spending p H lib S base P (inputCheck seen coins i tx) input out)
    (this : P.this = R.checker) (tools : Committing p H S base) (tap : TapLinked p H S base)
    (items : CoreWitness.WitnessInput p H S base R.witness src rows)
    (bytes : rows.map StackRow.bytes = R.items)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base R mine
      (k + scriptRequests (cost + witnessUnits R.items + 1) (24 * 2) n (24 * n)) u)
    (simple : SimpleScript n input.scriptSig.code.val) (few : n ≤ 1000)
    (pk : coin.output.scriptPubKey.code.val = versionOneScript program)
    (size : program.length = 32)
    (leaf : LeafRuns p H lib S base R.cell P.this flags (inputCheck seen coins i tx) rows
      program cost)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u := by
  rw [← at_.value] at next
  refine verifyNative services fixed code main p2sh on entry
    (runnable_simple (at_.sig ▸ simple)) (fun stack done => ?_) few
    (at_.lock.trans pk ▸ witnessProgram_versionOne size) (fun _ => ?_) next
  · simpa using eval_simple_length (at_.sig ▸ simple) (by simpa using few) done
  · have runs : Runs p H lib S base R.cell program (X86.Eval.Consensus.argument flags) P.this
        R.witness (cost + stackUnits rows) _ :=
      CoreTaproot.runs_taproot services.sha order cover services.faithful spend tools tap items
        size leaf
    rw [stackUnits_items, bytes, this, ← main.flagsArg] at runs
    exact fun {_ _ _ _ _} => Runs.native runs

/-- The checker and the transaction as the timelock opcodes read them. -/
theorem VerifySpend.timelock {ctx : Script.CheckContext} {tx : Word}
    (h : VerifySpend p H lib S base R table tx cache ctx flags) :
    TimelockArgs p H S base R.checker table tx ctx :=
  let E : EvalCall := {
    sp := 0
    g := 0
    back := 0
    guard := 0
    vec := 0
    blocks := []
    script := 0
    data := 0
    code := []
    flags := R.flags
    checker := R.checker
    version := 0
    err := 0
    cursor := 0 }
  (h.eval (E := E) rfl rfl rfl).timelock

/-- Bitcoin Core on RV64 agrees with the Script rule for every P2TR output,
every witness and every simple unlocking script, also if a tapscript makes a
number too long. -/
theorem agree_taproot_every (throws : Throws p H lib S base)
    (services : Services p H lib S base encode pair)
    (order : lib.Covers (Compare.library p)) (cover : lib.Covers (XOnly.library p encode))
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (main : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (spend : CoreTaproot.Spending p H lib S base P (inputCheck seen coins i tx) input out)
    (this : P.this = R.checker) (tools : Committing p H S base) (tap : TapLinked p H S base)
    (items : CoreWitness.WitnessInput p H S base R.witness src rows)
    (bytes : rows.map StackRow.bytes = R.items)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base R mine (k + scriptRequests
      (tapscriptNeed 402 (longest R.items) + witnessUnits R.items + 1) (24 * 2) n (24 * n)) u)
    (simple : SimpleScript n input.scriptSig.code.val) (few : n ≤ 1000)
    (pk : coin.output.scriptPubKey.code.val = versionOneScript program)
    (size : program.length = 32)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u :=
  agree_taproot services order cover fixed code main spend this tools tap items bytes p2sh on at_
    entry simple few pk size (bytes ▸ leafRuns_every services cover spend
      (this ▸ main.timelock) fun _ => throws) next

/-- Bitcoin Core on RV64 agrees with the Script rule for every P2TR output,
every witness and every simple unlocking script, when the tapscript that the
witness may reveal makes no number too long. -/
theorem agree_taproot_loop (services : Services p H lib S base encode pair)
    (order : lib.Covers (Compare.library p)) (cover : lib.Covers (XOnly.library p encode))
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (main : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (spend : CoreTaproot.Spending p H lib S base P (inputCheck seen coins i tx) input out)
    (this : P.this = R.checker) (tools : Committing p H S base) (tap : TapLinked p H S base)
    (items : CoreWitness.WitnessInput p H S base R.witness src rows)
    (bytes : rows.map StackRow.bytes = R.items)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base R mine (k + scriptRequests
      (tapscriptNeed 402 (longest R.items) + witnessUnits R.items + 1) (24 * 2) n (24 * n)) u)
    (simple : SimpleScript n input.scriptSig.code.val) (few : n ≤ 1000)
    (pk : coin.output.scriptPubKey.code.val = versionOneScript program)
    (size : program.length = 32)
    (numbers : TapNumbers flags (inputCheck seen coins i tx) R.items program)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u :=
  agree_taproot services order cover fixed code main spend this tools tap items bytes p2sh on at_
    entry simple few pk size (bytes ▸ leafRuns_loop services cover spend
      (this ▸ main.timelock) (bytes ▸ numbers)) next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
