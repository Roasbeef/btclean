import BtcLean.Script.Spend.CheckContext

/-!
  # The verdict of a checker with a signature cache

  A checker with a signature cache can only accept more than the consensus
  rule does, and only when it finds an entry for an invalid signature.
  `FalseHit` names that event for one query of a spend. The verdict is the
  consensus rule's own if no query of the spend is a false hit.

  An honest cache holds entries of the valid signatures in a log only. It has
  a false hit only if the input of that query is mistaken for one in the log.
  `Mistaken` names this for one query. No theorem here assumes that SHA-256
  has no collision. The condition is about the queries of the spend and the
  signatures in the log, which are finitely many given inputs.

  Checked claims:
  * `cachedCheck_fair`: without a false hit the verdict is `scriptCheck`.
  * `cachedCheck_none`: without a cache the verdict is `scriptCheck`.
  * `falseHit_mistaken`: a false hit in an honest cache is a mistaken query.
  * `cachedCheck_honest`: with an honest cache the verdict is `scriptCheck`,
    or a query of the spend is mistaken.
-/

namespace BtcLean.Script

open BtcLean.Secp256k1

namespace CheckContext

/-- The cache answers for a check that the transaction itself fails. -/
def FalseHit (ctx : CheckContext) (q : SpendQuery) : Prop :=
  ctx.hits q = true ∧ ctx.toSpendContext.spendChecker.answer q ≠ .ok true

variable {ctx : CheckContext} {log : List (List UInt8)}

/-- The input that the cache hashes to answer a query. There is none if the
query fails before the lookup. -/
def cacheInput (ctx : CheckContext) (cache : SignatureCache) : SpendQuery → Option (List UInt8)
  | .ecdsa sig key code version => do
    let type ← sig.getLast?
    let sighash ← ctx.ecdsaSighash code version type.toUInt32
    return cache.input 0x45 sighash.bytes key sig.dropLast
  | .schnorr annex ext sig key => do
    let (type, body) ← SpendContext.schnorrHashType sig
    let sighash ← Sighash.taproot ctx.spentOutputs ctx.tx ctx.index type annex ext
    return cache.input 0x53 sighash.bytes key body
  | .lockTime _ => none
  | .sequence _ => none

/-- The input of this query is mistaken for one in the log. -/
def Mistaken (ctx : CheckContext) (log : List (List UInt8)) (q : SpendQuery) : Prop :=
  ∃ cache ∈ ctx.cache, ∃ input ∈ ctx.cacheInput cache q, SignatureCache.Mistaken log input

/-- An accepted ECDSA check of the transaction is the verification behind the
entry. -/
private theorem ecdsa_valid {sig key code : List UInt8} {version : SigVersion} {type : UInt8}
    {sighash : Hash256} (last : sig.getLast? = some type)
    (hash : ctx.ecdsaSighash code version type.toUInt32 = some sighash)
    (ok : Ecdsa.verifyEncoded false key sig.dropLast sighash.bytes = true) :
    ctx.toSpendContext.checkEcdsa sig key code version = true := by
  simp [SpendContext.checkEcdsa, last, hash, ok]

/-- A false hit in an honest cache is a mistaken query. -/
theorem falseHit_mistaken (honest : ∀ cache ∈ ctx.cache, cache.Honest log) {q : SpendQuery}
    (bad : ctx.FalseHit q) : ctx.Mistaken log q := by
  obtain ⟨hit, wrong⟩ := bad
  cases found : ctx.cache with
  | none => simp [hits_plain found] at hit
  | some cache =>
    have fair := honest cache (by simp [found])
    cases q with
    | ecdsa sig key code version =>
      simp only [hits, hitsEcdsa] at hit
      split at hit
      · contradiction
      · rename_i type last
        split at hit
        · contradiction
        · rename_i sighash hash
          simp only [Bool.and_eq_true, knowsEcdsa, found] at hit
          rcases fair.ecdsa hit.1 hit.2 with ok | two
          · exact absurd (congrArg Except.ok (ecdsa_valid last hash ok)) wrong
          · exact ⟨cache, by simp [found], _, by simp [cacheInput, last, hash], two⟩
    | schnorr annex ext sig key =>
      simp only [hits, hitsSchnorr] at hit
      split at hit
      · contradiction
      · rename_i type body form
        split at hit
        · contradiction
        · rename_i sighash hash
          simp only [Bool.and_eq_true, beq_iff_eq, knowsSchnorr, found] at hit
          rcases fair.schnorr hit.1 hit.2 with ok | two
          · have valid := (ctx.toSpendContext.checkSchnorrSignature_eq_ok_iff annex ext sig key).mpr
              ⟨type, body, sighash, form, hash, ok⟩
            exact absurd (by simp [SpendChecker.answer, SpendContext.spendChecker, valid,
              Except.map]) wrong
          · exact ⟨cache, by simp [found], _, by simp [cacheInput, form, hash], two⟩
    | lockTime n => simp [hits] at hit
    | sequence n => simp [hits] at hit

/-- Without a false hit the checker agrees with the transaction. -/
theorem agreeOn (queries : List SpendQuery) (fair : ∀ q ∈ queries, ¬ctx.FalseHit q) :
    ctx.toSpendContext.spendChecker.AgreeOn ctx.spendChecker queries := by
  intro q mem
  rw [answer_spendChecker]
  split
  · rename_i hit
    exact not_not.mp fun wrong => fair q mem ⟨hit, wrong⟩
  · rfl

end CheckContext

/-- The check of input `i` with the signature cache `seen`. The spent outputs
are those of all the coins. -/
abbrev inputCheck (seen : Option SignatureCache) (coins : List Coin) (i : Nat) (tx : Tx) :
    CheckContext :=
  ⟨⟨coins.map Coin.output, i, tx⟩, seen⟩

/-- The script judgment of input `i` by a checker with the signature cache
`seen`. -/
def cachedCheck (seen : Option SignatureCache) (flags : Flags) (coins : List Coin) (i : Nat)
    (tx : Tx) : Bool :=
  scriptCheckBy flags (inputCheck seen coins i tx) coins i tx

variable {seen : Option SignatureCache} {flags : Flags} {coins : List Coin} {i : Nat} {tx : Tx}

/-- The judgment is that of the script rule on the input's scriptSig, the
coin's scriptPubKey and the input's witness. -/
theorem cachedCheck_eq {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin) :
    cachedCheck seen flags coins i tx =
      spendVerdict (verifyScriptBy flags (inputCheck seen coins i tx) input.scriptSig.code.val
        coin.output.scriptPubKey.code.val (tx.inputWitness i)) := by
  simp [cachedCheck, scriptCheckBy, ordered, selected, spent]

/-- The judgment is that of the consensus rule if none of the checks that the
rule asks for is a false hit. -/
theorem cachedCheck_fair
    (fair : ∀ q ∈ scriptCheckQueries flags
        (SpendContext.spendChecker ⟨coins.map Coin.output, i, tx⟩) coins i tx,
      ¬(inputCheck seen coins i tx).FalseHit q) :
    cachedCheck seen flags coins i tx = scriptCheck flags coins i tx :=
  (scriptCheck_congr_queries
    (CheckContext.agreeOn (ctx := inputCheck seen coins i tx) _ fair)).symm

/-- With a cache whose entries come from the valid signatures in the log, the
judgment is that of the consensus rule, unless a query of the spend is mistaken
for a signature in the log. -/
theorem cachedCheck_honest {log : List (List UInt8)} (honest : ∀ cache ∈ seen, cache.Honest log) :
    cachedCheck seen flags coins i tx = scriptCheck flags coins i tx ∨
      ∃ q ∈ scriptCheckQueries flags
        (SpendContext.spendChecker ⟨coins.map Coin.output, i, tx⟩) coins i tx,
        (inputCheck seen coins i tx).Mistaken log q := by
  by_cases fair : ∀ q ∈ scriptCheckQueries flags
      (SpendContext.spendChecker ⟨coins.map Coin.output, i, tx⟩) coins i tx,
    ¬(inputCheck seen coins i tx).FalseHit q
  · exact .inl (cachedCheck_fair fair)
  · push Not at fair
    obtain ⟨q, mem, bad⟩ := fair
    exact .inr ⟨q, mem, CheckContext.falseHit_mistaken honest bad⟩

/-- Without a cache the judgment is that of the consensus rule. -/
theorem cachedCheck_none : cachedCheck none flags coins i tx = scriptCheck flags coins i tx := by
  unfold cachedCheck
  rw [CheckContext.spendChecker_plain rfl]
  rfl

end BtcLean.Script
