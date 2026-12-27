import BtcLean.Impl.ISA.RV64.CoreScriptHashVerify
import BtcLean.Impl.ISA.Spend.LegacyRules
import BtcLean.Script.Spend.CachedSpend

/-!
  # P2SH on Bitcoin Core for RV64

  The unlocking script pushes the operands and the redeem script. The run of
  VerifyScript from its entry to its return is compared with `scriptCheck`.

  Checked claims:
  * The return value is one exactly if `scriptCheck` accepts, and the status
    word is the code of the reference error.
  * This holds for every P2SH spend whose opcodes have a proof.
  * In particular it holds for P2SH around P2PK and around P2PKH, for every signature,
    every key and every script hash, and also if the hash does not match.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open CoreSpend hiding Linked
open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (SimpleScript DataPushes KeyScript payToScriptHashScript
  eval_simple_length)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open CoreEval
open BtcLean.Script (Token cachedCheck inputCheck verifyScriptBy payToPubKeyHashScript)
open BtcLean.Secp256k1 (Point)

/-- The call checks input `i` of a transaction. -/
structure VerifyInput (R : VerifyCall) (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn)
    (coin : Coin) : Prop where
  /-- There is one coin for each input. -/
  ordered : coins.length = tx.body.inputs.val.length
  /-- The input. -/
  selected : tx.body.inputs.val[i]? = some input
  /-- Its coin. -/
  spent : coins[i]? = some coin
  /-- The unlocking script. -/
  sig : R.sigCode = input.scriptSig.code.val
  /-- The locking script. -/
  lock : R.lockCode = coin.output.scriptPubKey.code.val
  /-- The witness. -/
  items : R.items = tx.inputWitness i

variable {seen : Option Script.SignatureCache} {p : Permissions} {H : Heap (Data p)} {lib : Library}
  {S : Word × Nat} {base : Memory}
  {table cache image : Word} {R : VerifyCall} {mine : List (Word × Nat)} {k n first need : Nat}
  {u : State} {post : State → Prop} {flags : Script.Flags}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {tokens : List Token}
  {signature key redeem : Token} {hash inner : List UInt8}

/-- The return value is the judgment of the input. -/
theorem VerifyInput.value (at_ : VerifyInput R coins i tx input coin) :
    spendValue (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode R.items) =
      if cachedCheck seen flags coins i tx then 1 else 0 := by
  rw [Script.cachedCheck_eq at_.ordered at_.selected at_.spent, at_.sig, at_.lock, at_.items]
  cases verifyScriptBy flags (inputCheck seen coins i tx) input.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness i) <;> rfl

/-- Bitcoin Core on RV64 agrees with the Script rule for every P2SH spend
whose unlocking script and redeem script have only opcodes with a proof. -/
theorem agree_scriptHashAny (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (p2sh : flags.p2sh = true) (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base R mine (k + spendRequests first n need) u)
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (size : hash.length = 20)
    (runs : Runnable (Throws p H lib S base) .base flags (inputCheck seen coins i tx) first
      input.scriptSig.code.val [])
    (bound : ∀ stack, Script.eval flags .base ((inputCheck seen coins i
      tx).spendChecker.signatureChecker
      none none)
      0 input.scriptSig.code.val [] = .ok stack → stack.length ≤ n) (few : n ≤ 1000)
    (redeems : RedeemRuns (Throws p H lib S base) flags (inputCheck seen coins i tx)
      input.scriptSig.code.val coin.output.scriptPubKey.code.val need)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u := by
  rw [← at_.value] at next
  rw [← at_.sig] at runs bound redeems
  rw [← at_.lock] at redeems
  exact verifyScriptHash services fixed spend p2sh entry (at_.lock.trans pk) size runs bound few
    redeems next

/-- The storage requests that suffice for an unlocking script of `n` tokens
and a redeem script of `tokens` tokens, both of the single-key templates. -/
def verifyRequests (n tokens : Nat) : Nat := spendRequests (24 * n) n (24 * tokens)

/-- The same if the unlocking script consists of data pushes and the redeem
script is simple. -/
theorem agree_scriptHash (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (p2sh : flags.p2sh = true) (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base R mine (k + verifyRequests (tokens.length + 1) n) u)
    (unlock : DataPushes input.scriptSig.code.val (tokens ++ [redeem]))
    (small : input.scriptSig.code.val.length ≤ 10000)
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (size : hash.length = 20) (simple : SimpleScript n redeem.data)
    (few : tokens.length + 1 ≤ 1000)
    (plain : Script.witnessProgram? redeem.data = none)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have many := unlock.simple
  rw [List.length_append, List.length_singleton] at many
  refine agree_scriptHashAny services fixed spend p2sh at_ entry pk size (runnable_simple many)
    (fun stack done => ?_) few ?_ next
  · simpa using eval_simple_length many (by simpa using few) done
  · intro code rest legacy
    have first := unlock.eval_of_fits flags ((inputCheck seen coins i
      tx).spendChecker.signatureChecker
      none none)
      small (by simp; omega)
    rw [List.map_append, List.reverse_append] at first
    unfold Script.verifyLegacyStacks at legacy
    rw [first] at legacy
    have same : code = redeem.data := by
      dsimp only at legacy
      split at legacy
      · cases legacy
      · cases legacy
      · split_ifs at legacy
        exact (List.cons.inj (Except.ok.inj legacy)).1.symm
    exact same ▸ ⟨fun _ => runnable_simple simple, fun _ => plain⟩

/-- P2SH around P2PK. The unlocking script pushes a signature and the redeem
script, a key push followed by OP_CHECKSIG. -/
theorem agree_scriptHashPubKey (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (p2sh : flags.p2sh = true) (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base R mine (k + verifyRequests 2 2) u)
    (unlock : DataPushes input.scriptSig.code.val [signature, redeem])
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (size : hash.length = 20) (lock : KeyScript redeem.data key)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u :=
  agree_scriptHash (tokens := [signature]) services fixed spend p2sh at_ entry unlock
    (unlock.fits (by simp)) pk size lock.simple (by simp) lock.noTemplates.1 next

/-- P2SH around P2PKH. The unlocking script pushes a signature, a key and
the redeem script. -/
theorem agree_scriptHashKeyHash (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (p2sh : flags.p2sh = true) (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base R mine (k + verifyRequests 3 5) u)
    (unlock : DataPushes input.scriptSig.code.val [signature, key, redeem])
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (size : hash.length = 20) (lock : redeem.data = payToPubKeyHashScript inner)
    (width : inner.length = 20)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u :=
  agree_scriptHash (tokens := [signature, key]) services fixed spend p2sh at_ entry unlock
    (unlock.fits (by simp)) pk size
    (lock ▸ Spend.keyHashScript_simple width) (by simp)
    (by rw [lock]; exact (Spend.keyHash_noTemplates width).1) next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
