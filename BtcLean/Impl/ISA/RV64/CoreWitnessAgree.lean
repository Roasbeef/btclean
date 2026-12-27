import BtcLean.Impl.ISA.RV64.CoreScriptHashAgree
import BtcLean.Impl.ISA.RV64.CoreWitnessNative

/-!
  # P2WPKH and P2WSH on Bitcoin Core for RV64

  The run of VerifyScript from its entry to its return is compared with
  `scriptCheck` for a native witness program of version 0, with the P2SH and
  the witness rule on.

  Checked claims:
  * The return value is one exactly if `scriptCheck` accepts, and the status
    word is the code of the reference error.
  * This holds for P2WPKH with every witness, for P2WSH with every witness
    whose script has only opcodes with a proof, and for every program of
    another size. The unlocking script need not be empty, and the hash need
    not match.
  * P2WSH around P2PK and around P2PKH are two cases of it.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (SimpleScript KeyScript versionZeroScript
  eval_simple_length witnessProgram_versionZero)
open BtcLean.Impl.ISA.X86.ScriptHash (spendStatus)
open BtcLean.Script (Token cachedCheck inputCheck verifyScriptBy payToPubKeyHashScript)
open BtcLean.Secp256k1 (Point)
open CoreEval
open CoreSpend hiding Linked

variable {seen : Option Script.SignatureCache} {p : Permissions} {H : Heap (Data p)} {lib : Library}
  {S : Word × Nat} {base : Memory}
  {table cache image src : Word} {R : VerifyCall} {rows : List StackRow}
  {mine : List (Word × Nat)} {k n need : Nat} {u : State} {post : State → Prop}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {key : Token}
  {program signature pubkey script inner : List UInt8}

/-- A simple script leaves at most one element for each token. -/
private theorem simpleBound {code : List UInt8} (simple : SimpleScript n code) (few : n ≤ 1000)
    {ctx : Script.CheckContext} (stack : List (List UInt8))
    (done : Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0 code [] = .ok
      stack) :
    stack.length ≤ n := by
  simpa using eval_simple_length simple (by simpa using few) done

/-- Bitcoin Core on RV64 agrees with the Script rule for every P2WPKH
output, every witness and every simple unlocking script. -/
theorem agree_witnessKeyHash (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx) True) (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base R mine
      (k + scriptRequests (24 * 5 + witnessUnits (tx.inputWitness i) + 1) (24 * 2) n (24 * n)) u)
    (simple : SimpleScript n input.scriptSig.code.val) (few : n ≤ 1000)
    (pk : coin.output.scriptPubKey.code.val = versionZeroScript program)
    (size : program.length = 20)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u := by
  rw [← at_.value] at next
  rw [← at_.items] at entry
  exact verifyNative services fixed code spend p2sh on entry
    (runnable_simple (at_.sig ▸ simple)) (simpleBound (at_.sig ▸ simple) few) few
    (at_.lock.trans pk ▸ witnessProgram_versionZero (by omega) (by omega))
    (fun _ => CoreWitness.runs_keyHash services spend witness trivial size) next

/-- Bitcoin Core on RV64 agrees with the Script rule for every P2WSH output
and every witness, if all opcodes of the script with
the committed hash have a proof. -/
theorem agree_witnessScriptHash (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx) True) (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base R mine
      (k + scriptRequests (need + wide (tx.inputWitness i).length +
        witnessUnits (tx.inputWitness i) + 1) (24 * 2) n (24 * n)) u)
    (simple : SimpleScript n input.scriptSig.code.val) (few : n ≤ 1000)
    (pk : coin.output.scriptPubKey.code.val = versionZeroScript program)
    (size : program.length = 32)
    (known : CoreWitness.ScriptRuns (Throws p H lib S base) flags (inputCheck seen coins i tx)
      (tx.inputWitness i) program need)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u := by
  rw [← at_.value] at next
  rw [← at_.items] at entry known
  exact verifyNative services fixed code spend p2sh on entry
    (runnable_simple (at_.sig ▸ simple)) (simpleBound (at_.sig ▸ simple) few) few
    (at_.lock.trans pk ▸ witnessProgram_versionZero (by omega) (by omega))
    (fun _ => CoreWitness.runs_scriptHash services spend witness trivial size known) next

/-- Bitcoin Core on RV64 agrees with the Script rule for a version 0
program that has neither 20 nor 32 bytes. -/
theorem agree_witnessWrongSize (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx) True) (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base R mine
      (k + scriptRequests 1 (24 * 2) n (24 * n)) u)
    (simple : SimpleScript n input.scriptSig.code.val) (few : n ≤ 1000)
    (pk : coin.output.scriptPubKey.code.val = versionZeroScript program)
    (low : 2 ≤ program.length) (high : program.length ≤ 40)
    (other : program.length ≠ 20) (other' : program.length ≠ 32)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u := by
  rw [← at_.value] at next
  exact verifyNative (need := 0) services fixed code spend p2sh on entry
    (runnable_simple (at_.sig ▸ simple)) (simpleBound (at_.sig ▸ simple) few) few
    (at_.lock.trans pk ▸ witnessProgram_versionZero low high)
    (fun _ => CoreWitness.runs_wrongSize services witness other other') next

/-- P2WSH around P2PK. The witness is a signature and the script, a key push
followed by OP_CHECKSIG. -/
theorem agree_witnessPubKey (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx) True) (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base R mine
      (k + scriptRequests (24 * 2 + witnessUnits (tx.inputWitness i) + 1) (24 * 2) n (24 * n)) u)
    (simple : SimpleScript n input.scriptSig.code.val) (few : n ≤ 1000)
    (pk : coin.output.scriptPubKey.code.val = versionZeroScript program)
    (size : program.length = 32) (supplied : tx.inputWitness i = [signature, script])
    (lock : KeyScript script key)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u :=
  agree_witnessScriptHash (need := 24 * 2) services fixed code spend witness p2sh on at_
    (by rwa [show wide (tx.inputWitness i).length = 0 by rw [supplied]; exact wide_zero (by simp),
      Nat.add_zero]) simple few pk size
    (.simple fun code last _ => by
      rw [supplied] at last
      obtain rfl : script = code := Option.some.inj last
      exact lock.simple) next

/-- P2WSH around P2PKH. The witness is a signature, a key and the script. -/
theorem agree_witnessScriptKeyHash (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx) True) (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base R mine
      (k + scriptRequests (24 * 5 + witnessUnits (tx.inputWitness i) + 1) (24 * 2) n (24 * n)) u)
    (simple : SimpleScript n input.scriptSig.code.val) (few : n ≤ 1000)
    (pk : coin.output.scriptPubKey.code.val = versionZeroScript program)
    (size : program.length = 32) (width : inner.length = 20)
    (supplied : tx.inputWitness i = [signature, pubkey, payToPubKeyHashScript inner])
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u :=
  agree_witnessScriptHash (need := 24 * 5) services fixed code spend witness p2sh on at_
    (by rwa [show wide (tx.inputWitness i).length = 0 by rw [supplied]; exact wide_zero (by simp),
      Nat.add_zero]) simple few pk size
    (.simple fun code last _ => by
      rw [supplied] at last
      obtain rfl : payToPubKeyHashScript inner = code := Option.some.inj last
      exact Spend.keyHashScript_simple width)
    next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
