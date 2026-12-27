import BtcLean.Script.Spend.CheckContext

/-!
  # The verdict of a checker with a signature cache

  A checker with a signature cache can only accept more than the consensus
  rule does, and only when it finds an entry for an invalid signature.
  `FalseHit` names that event for one query of a spend. The verdict is the
  consensus rule's own if no query of the spend is a false hit.

  A cache that holds entries of valid signatures only has no false hit
  unless SHA-256 has a collision. `Collides` names two colliding inputs. No
  theorem here assumes that SHA-256 has no collision.

  Checked claims:
  * `cachedCheck_fair`: without a false hit the verdict is `scriptCheck`.
  * `cachedCheck_none`: without a cache the verdict is `scriptCheck`.
  * `falseHit_collision`: a false hit in an honest cache exhibits a collision
    of SHA-256.
  * `cachedCheck_honest`: with an honest cache the verdict is
    `scriptCheck`, or such a collision exists.
-/

namespace BtcLean.Script

open BtcLean.Secp256k1

namespace CheckContext

/-- The cache answers for a check that the transaction itself fails. -/
def FalseHit (ctx : CheckContext) (q : SpendQuery) : Prop :=
  ctx.hits q = true ∧ ctx.toSpendContext.spendChecker.answer q ≠ .ok true

variable {ctx : CheckContext}

/-- Two different inputs of the cache's hash have the same digest. -/
def Collides (ctx : CheckContext) : Prop :=
  ∃ cache ∈ ctx.cache, ∃ (kind : UInt8) (sighash key body other : List UInt8),
    Collision Sha256.sha256 (cache.input kind sighash key body) other

/-- An accepted ECDSA check of the transaction is the verification behind the
entry. -/
private theorem ecdsa_valid {sig key code : List UInt8} {version : SigVersion} {type : UInt8}
    {sighash : Hash256} (last : sig.getLast? = some type)
    (hash : ctx.ecdsaSighash code version type.toUInt32 = some sighash)
    (ok : Ecdsa.verifyEncoded false key sig.dropLast sighash.bytes = true) :
    ctx.toSpendContext.checkEcdsa sig key code version = true := by
  simp [SpendContext.checkEcdsa, last, hash, ok]

/-- A false hit in an honest cache exhibits a collision of SHA-256. -/
theorem falseHit_collision (honest : ∀ cache ∈ ctx.cache, cache.Honest) {q : SpendQuery}
    (bad : ctx.FalseHit q) : ctx.Collides := by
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
          rcases fair.ecdsa hit.1 hit.2 with ok | ⟨other, two⟩
          · exact absurd (congrArg Except.ok (ecdsa_valid last hash ok)) wrong
          · exact ⟨cache, by simp [found], _, _, _, _, other, two⟩
    | schnorr annex ext sig key =>
      simp only [hits, hitsSchnorr] at hit
      split at hit
      · contradiction
      · rename_i type body form
        split at hit
        · contradiction
        · rename_i sighash hash
          simp only [Bool.and_eq_true, beq_iff_eq, knowsSchnorr, found] at hit
          rcases fair.schnorr hit.1 hit.2 with ok | ⟨other, two⟩
          · have valid := (ctx.toSpendContext.checkSchnorrSignature_eq_ok_iff annex ext sig key).mpr
              ⟨type, body, sighash, form, hash, ok⟩
            exact absurd (by simp [SpendChecker.answer, SpendContext.spendChecker, valid,
              Except.map]) wrong
          · exact ⟨cache, by simp [found], _, _, _, _, other, two⟩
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

/-- With a cache whose entries come from valid signatures, the judgment is
that of the consensus rule, unless two inputs of the cache's hash collide. -/
theorem cachedCheck_honest (honest : ∀ cache ∈ seen, cache.Honest) :
    cachedCheck seen flags coins i tx = scriptCheck flags coins i tx ∨
      (inputCheck seen coins i tx).Collides := by
  by_cases fair : ∀ q ∈ scriptCheckQueries flags
      (SpendContext.spendChecker ⟨coins.map Coin.output, i, tx⟩) coins i tx,
    ¬(inputCheck seen coins i tx).FalseHit q
  · exact .inl (cachedCheck_fair fair)
  · push Not at fair
    obtain ⟨q, -, bad⟩ := fair
    exact .inr (CheckContext.falseHit_collision honest bad)

/-- Without a cache the judgment is that of the consensus rule. -/
theorem cachedCheck_none : cachedCheck none flags coins i tx = scriptCheck flags coins i tx := by
  unfold cachedCheck
  rw [CheckContext.spendChecker_plain rfl]
  rfl

end BtcLean.Script
