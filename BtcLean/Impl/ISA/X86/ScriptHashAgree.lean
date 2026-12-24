import BtcLean.Impl.ISA.Spend.LegacyRules
import BtcLean.Impl.ISA.X86.ScriptHashVerify

/-!
  # P2SH on Bitcoin Core for x86-64

  The unlocking script pushes the operands and the redeem script. The run of
  VerifyScript from its entry to its return is compared with `scriptCheck`.

  Checked claims:
  * RAX is one exactly if `scriptCheck` accepts, and the status word is the
    code of the reference error.
  * This holds for P2SH around P2PK and around P2PKH, for every signature,
    every key and every script hash, and also if the hash does not match.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (SimpleScript DataPushes KeyScript payToScriptHashScript inputSpend)
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (Token scriptCheck verifyScript payToPubKeyHashScript)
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

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs table cache image : Word} {R : VerifyCall} {mine : List (Word × Nat)} {k n : Nat}
  {u : State} {post : State → Prop} {flags : Script.Flags}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {tokens : List Token}
  {signature key redeem : Token} {hash inner : List UInt8}

/-- The return value is the judgment of the input. -/
theorem VerifyInput.value (at_ : VerifyInput R coins i tx input coin) :
    spendValue (verifyScript flags (inputSpend coins i tx) R.sigCode R.lockCode R.items) =
      if scriptCheck flags coins i tx then 1 else 0 := by
  rw [Script.scriptCheck_eq flags at_.ordered at_.selected at_.spent, at_.sig, at_.lock, at_.items]
  cases verifyScript flags (inputSpend coins i tx) input.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness i) <;> rfl

/-- Bitcoin Core on x86-64 agrees with the Script rule for every P2SH spend
whose unlocking script consists of data pushes and whose redeem script is
simple. -/
theorem agree_scriptHash (services : Services p H lib S base encode pair)
    (cover : lib.Covers (pushLibrary p)) (fixed : VerifyFixed p H lib S base u.mem fs R)
    (spend : VerifySpend p H S base R table image cache (inputSpend coins i tx) flags)
    (p2sh : flags.p2sh = true) (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base fs R mine (k + verifyRequests (tokens.length + 1) n) u)
    (unlock : DataPushes input.scriptSig.code.val (tokens ++ [redeem]))
    (small : input.scriptSig.code.val.length ≤ 10000)
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (size : hash.length = 20) (some : redeem.data ≠ []) (simple : SimpleScript n redeem.data)
    (few : tokens.length + 1 + n ≤ 682) (few3 : tokens.length + 4 ≤ 682)
    (plain : Script.witnessProgram? redeem.data = none)
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (if scriptCheck flags coins i tx then 1 else 0)
        (spendStatus (verifyScript flags (inputSpend coins i tx) R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  rw [← at_.value] at next
  have many := unlock.simple
  rw [List.length_append, List.length_singleton] at many
  refine verifyScriptHash services cover fixed spend p2sh entry (at_.lock.trans pk) size ?_
    (at_.sig ▸ many) few (by omega) ?_ next
  · rw [at_.sig]
    exact fun empty => by simpa using unlock.nil_iff.mp empty
  · intro code rest legacy
    have first := unlock.eval_of_fits flags ((inputSpend coins i tx).signatureChecker none none)
      small (by simp; omega)
    rw [← at_.sig, List.map_append, List.reverse_append] at first
    unfold Script.verifyLegacyStacks at legacy
    rw [first] at legacy
    have same : code = redeem.data := by
      dsimp only at legacy
      split at legacy
      · cases legacy
      · cases legacy
      · split_ifs at legacy
        exact (List.cons.inj (Except.ok.inj legacy)).1.symm
    exact same ▸ ⟨some, simple, fun _ => plain⟩

/-- P2SH around P2PK. The unlocking script pushes a signature and the redeem
script, a key push followed by OP_CHECKSIG. -/
theorem agree_scriptHashPubKey (services : Services p H lib S base encode pair)
    (cover : lib.Covers (pushLibrary p)) (fixed : VerifyFixed p H lib S base u.mem fs R)
    (spend : VerifySpend p H S base R table image cache (inputSpend coins i tx) flags)
    (p2sh : flags.p2sh = true) (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base fs R mine (k + verifyRequests 2 2) u)
    (unlock : DataPushes input.scriptSig.code.val [signature, redeem])
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (size : hash.length = 20) (lock : KeyScript redeem.data key)
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (if scriptCheck flags coins i tx then 1 else 0)
        (spendStatus (verifyScript flags (inputSpend coins i tx) R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  refine agree_scriptHash (tokens := [signature]) services cover fixed spend p2sh at_ entry unlock
    (unlock.fits (by simp)) pk size ?_ lock.simple (by simp) (by simp) lock.noTemplates.1 next
  obtain ⟨tail, eq, -⟩ := lock.read
  rw [eq]
  exact List.cons_ne_nil _ _

/-- P2SH around P2PKH. The unlocking script pushes a signature, a key and
the redeem script. -/
theorem agree_scriptHashKeyHash (services : Services p H lib S base encode pair)
    (cover : lib.Covers (pushLibrary p)) (fixed : VerifyFixed p H lib S base u.mem fs R)
    (spend : VerifySpend p H S base R table image cache (inputSpend coins i tx) flags)
    (p2sh : flags.p2sh = true) (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base fs R mine (k + verifyRequests 3 5) u)
    (unlock : DataPushes input.scriptSig.code.val [signature, key, redeem])
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (size : hash.length = 20) (lock : redeem.data = payToPubKeyHashScript inner)
    (width : inner.length = 20)
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (if scriptCheck flags coins i tx then 1 else 0)
        (spendStatus (verifyScript flags (inputSpend coins i tx) R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u :=
  agree_scriptHash (tokens := [signature, key]) services cover fixed spend p2sh at_ entry unlock
    (unlock.fits (by simp)) pk size (by rw [lock]; simp [payToPubKeyHashScript])
    (lock ▸ Spend.keyHashScript_simple width) (by simp) (by simp)
    (by rw [lock]; exact (Spend.keyHash_noTemplates width).1) next

end BtcLean.Impl.ISA.X86.ScriptHash
