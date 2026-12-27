import BtcLean.Impl.ISA.RV64.CoreNestedVerify
import BtcLean.Impl.ISA.RV64.CoreScriptHashAgree

/-!
  # P2WPKH and P2WSH inside P2SH on Bitcoin Core for RV64

  The locking script is a script hash and the redeem script is OP_0 with a
  push of the program. The run of VerifyScript from its entry to its return
  is compared with `scriptCheck`, with the P2SH and the witness rule on.

  Checked claims:
  * The return value is one exactly if `scriptCheck` accepts, and the status
    word is the code of the reference error.
  * This holds for P2WPKH with every witness, for P2WSH with every witness
    whose script has only opcodes with a proof, and for every program of
    another size.
  * The unlocking script consists of data pushes, and the redeem script is
    the last one. There may be more pushes, the last push need not be the
    shortest one, and no hash need match.
  * P2WSH around P2PK and around P2PKH are two cases of it.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (SimpleScript DataPushes KeyScript payToScriptHashScript
  versionZeroScript eval_simple_length witnessProgram_versionZero)
open BtcLean.Impl.ISA.X86.ScriptHash (spendStatus)
open CoreEval
open CoreSpend hiding Linked
open BtcLean.Script (Token CheckContext cachedCheck inputCheck verifyScriptBy verifyWitnessProgramBy
  payToPubKeyHashScript pushEncoding)
open BtcLean.Secp256k1 (Point)

variable {seen : Option Script.SignatureCache} {p : Permissions} {H : Heap (Data p)} {lib : Library}
  {S : Word × Nat} {base : Memory}
  {table cache image src : Word} {R : VerifyCall} {rows : List StackRow}
  {mine : List (Word × Nat)} {k need : Nat} {u : State} {post : State → Prop}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {tokens : List Token}
  {redeem key : Token} {hash program signature pubkey script inner : List UInt8}

/-- The storage requests for `n` pushes in the unlocking script, if
VerifyWitnessProgram needs `need`. -/
def nestedRequests (need n : Nat) : Nat := scriptRequests (need + 52) (24 * 3) n (24 * n)

/-- The unlocking script and the locking script of a nested witness program. -/
structure NestedInput (R : VerifyCall) (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn)
    (coin : Coin) (tokens : List Token) (redeem : Token) (hash program : List UInt8) : Prop
    extends VerifyInput R coins i tx input coin where
  /-- The unlocking script pushes the redeem script last. -/
  unlock : DataPushes input.scriptSig.code.val (tokens ++ [redeem])
  /-- It has at most 10000 bytes. -/
  small : input.scriptSig.code.val.length ≤ 10000
  /-- It has at most 1000 pushes. -/
  few : tokens.length + 1 ≤ 1000
  /-- The locking script is a script hash. -/
  pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash
  /-- The hash has 20 bytes. -/
  width : hash.length = 20
  /-- The redeem script is a witness program of version 0. -/
  nested : redeem.data = versionZeroScript program

/-- The redeem script is on top after the first two scripts. -/
private theorem NestedInput.top (at_ : NestedInput R coins i tx input coin tokens redeem hash
      program) {ctx : CheckContext} {code : List UInt8} {rest : List (List UInt8)}
    (legacy : Script.verifyLegacyStacks flags (ctx.spendChecker.signatureChecker none none)
      R.sigCode
      R.lockCode = .ok (code :: rest)) : code = versionZeroScript program := by
  have first := at_.unlock.eval_of_fits flags (ctx.spendChecker.signatureChecker none none)
    at_.small (by
    simpa using at_.few)
  rw [← at_.sig, List.map_append, List.reverse_append] at first
  unfold Script.verifyLegacyStacks at legacy
  rw [first] at legacy
  dsimp only at legacy
  split at legacy
  · cases legacy
  · cases legacy
  · split_ifs at legacy
    exact (List.cons.inj (Except.ok.inj legacy)).1.symm.trans at_.nested

/-- Bitcoin Core on RV64 agrees with the Script rule for a nested witness
program of version 0 whenever VerifyWitnessProgram has the reference verdict
for the program. -/
theorem agree_nested (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : NestedInput R coins i tx input coin tokens redeem hash program)
    (entry : VerifyEntry p H S base R mine
      (k + nestedRequests need (tokens.length + 1)) u)
    (low : 2 ≤ program.length) (high : program.length ≤ 40)
    (runs : CoreWitness.ProgramRuns p H lib S base R.cell 0 true program R.flags R.checker R.witness
      need (verifyWitnessProgramBy flags (inputCheck seen coins i tx) R.items 0 program true))
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u := by
  rw [← at_.value] at next
  have simple := at_.unlock.simple
  rw [List.length_append, List.length_singleton, ← at_.sig] at simple
  exact verifyNested services fixed code spend p2sh on entry (runnable_simple simple)
    (fun _ done => by simpa using eval_simple_length simple (by simpa using at_.few) done) at_.few
    (at_.lock.trans at_.pk) at_.width (fun _ _ legacy => at_.top legacy)
    (witnessProgram_versionZero low high) (fun _ => runs) next

/-- P2WPKH inside P2SH. The witness is arbitrary. -/
theorem agree_nestedKeyHash (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx) True) (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : NestedInput R coins i tx input coin tokens redeem hash program)
    (entry : VerifyEntry p H S base R mine
      (k + nestedRequests (24 * 5 + witnessUnits (tx.inputWitness i)) (tokens.length + 1)) u)
    (size : program.length = 20)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u := by
  rw [← at_.items] at entry
  exact agree_nested services fixed code spend p2sh on at_ entry (by omega) (by omega)
    (CoreWitness.runs_keyHash services spend witness trivial size) next

/-- P2WSH inside P2SH. The witness is arbitrary, but all opcodes of the script
with the committed hash have a proof. -/
theorem agree_nestedScriptHash (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx) True) (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : NestedInput R coins i tx input coin tokens redeem hash program)
    (entry : VerifyEntry p H S base R mine
      (k + nestedRequests (need + wide (tx.inputWitness i).length +
        witnessUnits (tx.inputWitness i)) (tokens.length + 1)) u)
    (size : program.length = 32)
    (known : CoreWitness.ScriptRuns (Throws p H lib S base) flags (inputCheck seen coins i tx)
      (tx.inputWitness i) program need)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u := by
  rw [← at_.items] at entry known
  exact agree_nested services fixed code spend p2sh on at_ entry (by omega) (by omega)
    (CoreWitness.runs_scriptHash services spend witness trivial size known) next

/-- A nested version 0 program that has neither 20 nor 32 bytes. -/
theorem agree_nestedWrongSize (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx) True) (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : NestedInput R coins i tx input coin tokens redeem hash program)
    (entry : VerifyEntry p H S base R mine
      (k + nestedRequests 0 (tokens.length + 1)) u)
    (low : 2 ≤ program.length) (high : program.length ≤ 40)
    (other : program.length ≠ 20) (other' : program.length ≠ 32)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u :=
  agree_nested (need := 0) services fixed code spend p2sh on at_ entry low high
    (CoreWitness.runs_wrongSize services witness other other') next

/-- P2WSH around P2PK inside P2SH. The witness is a signature and the script,
a key push followed by OP_CHECKSIG. -/
theorem agree_nestedPubKey (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx) True) (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : NestedInput R coins i tx input coin tokens redeem hash program)
    (entry : VerifyEntry p H S base R mine
      (k + nestedRequests (24 * 2 + witnessUnits (tx.inputWitness i)) (tokens.length + 1)) u)
    (size : program.length = 32)
    (supplied : tx.inputWitness i = [signature, script]) (lock : KeyScript script key)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u :=
  agree_nestedScriptHash (need := 24 * 2) services fixed code spend witness p2sh on at_
    (by rwa [show wide (tx.inputWitness i).length = 0 by rw [supplied]; exact wide_zero (by simp),
      Nat.add_zero]) size
    (.simple fun code last _ => by
      rw [supplied] at last
      obtain rfl : script = code := Option.some.inj last
      exact lock.simple) next

/-- P2WSH around P2PKH inside P2SH. The witness is a signature, a key and the
script. -/
theorem agree_nestedScriptKeyHash (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R) (code : CoreWitness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (witness : CoreWitness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx) True) (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (at_ : NestedInput R coins i tx input coin tokens redeem hash program)
    (entry : VerifyEntry p H S base R mine
      (k + nestedRequests (24 * 5 + witnessUnits (tx.inputWitness i)) (tokens.length + 1)) u)
    (size : program.length = 32)
    (supplied : tx.inputWitness i = [signature, pubkey, payToPubKeyHashScript inner])
    (innerWidth : inner.length = 20)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u :=
  agree_nestedScriptHash (need := 24 * 5) services fixed code spend witness p2sh on at_
    (by rwa [show wide (tx.inputWitness i).length = 0 by rw [supplied]; exact wide_zero (by simp),
      Nat.add_zero]) size
    (.simple fun code last _ => by
      rw [supplied] at last
      obtain rfl : payToPubKeyHashScript inner = code := Option.some.inj last
      exact Spend.keyHashScript_simple innerWidth) next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
