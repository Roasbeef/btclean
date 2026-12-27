import BtcLean.Script.Spend.SignatureCache
import BtcLean.Script.Spend.SpendQueries

/-!
  # The transaction checker with a signature cache

  Bitcoin Core validates blocks with `CachingTransactionSignatureChecker`
  (`src/script/sigcache.h`, v28.0). It is `GenericTransactionSignatureChecker`
  with one difference: before it verifies a signature it looks for the
  signature in the cache, and an entry found there counts as valid. A
  `CheckContext` is a spend together with that cache, or without a cache for
  the generic class.

  * ECDSA: a nonempty signature under a key of the announced length asks the
    cache for the entry of its signature hash, its key and its DER bytes.
  * Schnorr: a signature with a hash type and a defined signature hash asks
    for the entry of that hash, its key of 32 bytes and its 64 bytes.
  * Every other failure comes before the lookup. The lock-time checks do not
    use the cache.

  Checked claims:
  * `answer_spendChecker`: every answer is that of the transaction itself,
    except that a cached signature is accepted.
  * `spendChecker_plain`: without a cache the answers are those of the
    transaction itself.
-/

namespace BtcLean.Script

open BtcLean.Secp256k1

/-- A spend and the signature cache of its checker, if there is one. -/
structure CheckContext extends SpendContext where
  /-- The signature cache. -/
  cache : Option SignatureCache

namespace CheckContext

/-- The cache has the entry of this ECDSA signature. -/
def knowsEcdsa (ctx : CheckContext) (sighash key body : List UInt8) : Bool :=
  match ctx.cache with
  | none => false
  | some cache => cache.known (cache.ecdsaEntry sighash key body)

/-- The cache has the entry of this Schnorr signature. -/
def knowsSchnorr (ctx : CheckContext) (sighash key body : List UInt8) : Bool :=
  match ctx.cache with
  | none => false
  | some cache => cache.known (cache.schnorrEntry sighash key body)

/-- The ECDSA check finds its signature in the cache. -/
def hitsEcdsa (ctx : CheckContext) (sig pubkey scriptCode : List UInt8)
    (sigVersion : SigVersion) : Bool :=
  match sig.getLast? with
  | none => false
  | some hashType =>
    match ctx.ecdsaSighash scriptCode sigVersion hashType.toUInt32 with
    | none => false
    | some sighash => hasKeyLength pubkey && ctx.knowsEcdsa sighash.bytes pubkey sig.dropLast

/-- The Schnorr check finds its signature in the cache. -/
def hitsSchnorr (ctx : CheckContext) (annex : Option (List UInt8))
    (ext : Option Sighash.ScriptPathExtension) (sig pubkey : List UInt8) : Bool :=
  match SpendContext.schnorrHashType sig with
  | none => false
  | some (hashType, body) =>
    match Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType annex ext with
    | none => false
    | some sighash => pubkey.length == 32 && ctx.knowsSchnorr sighash.bytes pubkey body

/-- `CheckECDSASignature` with the cache. -/
def checkEcdsa (ctx : CheckContext) (sig pubkey scriptCode : List UInt8)
    (sigVersion : SigVersion) : Bool :=
  ctx.toSpendContext.checkEcdsa sig pubkey scriptCode sigVersion ||
    ctx.hitsEcdsa sig pubkey scriptCode sigVersion

/-- `CheckSchnorrSignature` with the cache. -/
def checkSchnorrSignature (ctx : CheckContext) (annex : Option (List UInt8))
    (ext : Option Sighash.ScriptPathExtension) (sig pubkey : List UInt8) :
    Except SpendError Unit :=
  if ctx.hitsSchnorr annex ext sig pubkey then .ok ()
  else ctx.toSpendContext.checkSchnorrSignature annex ext sig pubkey

/-- The verification of a Schnorr signature body under a hash type, with the
cache. -/
def verifySchnorrWith (ctx : CheckContext) (annex : Option (List UInt8))
    (ext : Option Sighash.ScriptPathExtension) (pubkey : List UInt8) (hashType : UInt8)
    (body : List UInt8) : Except SpendError Unit :=
  match Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType annex ext with
  | none => .error .schnorrSigHashType
  | some sighash =>
    if ctx.knowsSchnorr sighash.bytes pubkey body || Schnorr.verify pubkey sighash.bytes body then
      .ok ()
    else .error .schnorrSig

/-- The answers of the checker to the checks of a spend. -/
def spendChecker (ctx : CheckContext) : SpendChecker :=
  ⟨ctx.checkEcdsa, ctx.checkSchnorrSignature, ctx.checkLockTime, ctx.checkSequence⟩

/-- Its answer to an ECDSA check. -/
@[simp] theorem spendChecker_checkEcdsa (ctx : CheckContext) :
    ctx.spendChecker.checkEcdsa = ctx.checkEcdsa := rfl

/-- Its answer to a Schnorr check. -/
@[simp] theorem spendChecker_checkSchnorr (ctx : CheckContext) :
    ctx.spendChecker.checkSchnorr = ctx.checkSchnorrSignature := rfl

/-- Its answer to a lock-time check. -/
@[simp] theorem spendChecker_checkLockTime (ctx : CheckContext) :
    ctx.spendChecker.checkLockTime = ctx.toSpendContext.checkLockTime := rfl

/-- Its answer to a sequence check. -/
@[simp] theorem spendChecker_checkSequence (ctx : CheckContext) :
    ctx.spendChecker.checkSequence = ctx.toSpendContext.checkSequence := rfl

/-- A checker is used through its answers. -/
instance instCoeSpendChecker : Coe CheckContext SpendChecker := ⟨spendChecker⟩

/-- A query is answered from the cache. -/
def hits (ctx : CheckContext) : SpendQuery → Bool
  | .ecdsa sig pubkey scriptCode sigVersion => ctx.hitsEcdsa sig pubkey scriptCode sigVersion
  | .schnorr annex ext sig pubkey => ctx.hitsSchnorr annex ext sig pubkey
  | .lockTime _ => false
  | .sequence _ => false

variable {ctx : CheckContext}

/-- A Schnorr signature with a hash type is verified with the cache. -/
theorem checkSchnorrSignature_body {annex : Option (List UInt8)}
    {ext : Option Sighash.ScriptPathExtension} {sig key body : List UInt8} {type : UInt8}
    (size : key.length = 32) (form : SpendContext.schnorrHashType sig = some (type, body)) :
    ctx.checkSchnorrSignature annex ext sig key =
      ctx.verifySchnorrWith annex ext key type body := by
  have own : ctx.toSpendContext.checkSchnorrSignature annex ext sig key =
      ctx.toSpendContext.verifySchnorrWith annex ext key type body := by
    unfold SpendContext.schnorrHashType at form
    unfold SpendContext.checkSchnorrSignature
    split_ifs at form ⊢ <;> simp_all
  simp only [checkSchnorrSignature, hitsSchnorr, form, verifySchnorrWith, own,
    SpendContext.verifySchnorrWith, size, beq_self_eq_true, Bool.true_and]
  cases Sighash.taproot ctx.spentOutputs ctx.tx ctx.index type annex ext with
  | none => simp
  | some sighash => by_cases known : ctx.knowsSchnorr sighash.bytes key body <;> simp [known]

/-- A signature without a hash type fails as it does without the cache. -/
theorem checkSchnorrSignature_bad {annex : Option (List UInt8)}
    {ext : Option Sighash.ScriptPathExtension} {sig key : List UInt8}
    (form : SpendContext.schnorrHashType sig = none) :
    ctx.checkSchnorrSignature annex ext sig key =
      ctx.toSpendContext.checkSchnorrSignature annex ext sig key := by
  simp [checkSchnorrSignature, hitsSchnorr, form]

/-- Every answer is that of the transaction itself, except that a cached
signature is accepted. -/
theorem answer_spendChecker (q : SpendQuery) :
    ctx.spendChecker.answer q =
      if ctx.hits q then .ok true else ctx.toSpendContext.spendChecker.answer q := by
  cases q with
  | ecdsa sig key code version =>
    simp only [SpendChecker.answer, spendChecker, checkEcdsa, hits, SpendContext.spendChecker]
    by_cases hit : ctx.hitsEcdsa sig key code version <;> simp [hit]
  | schnorr annex ext sig key =>
    simp only [SpendChecker.answer, spendChecker, checkSchnorrSignature, hits,
      SpendContext.spendChecker]
    by_cases hit : ctx.hitsSchnorr annex ext sig key <;> simp [hit, Except.map]
  | lockTime n => rfl
  | sequence n => rfl

/-- Nothing is found without a cache. -/
theorem hits_plain (plain : ctx.cache = none) (q : SpendQuery) : ctx.hits q = false := by
  cases q <;> simp only [hits, hitsEcdsa, hitsSchnorr, knowsEcdsa, knowsSchnorr, plain,
    Bool.and_false] <;> (repeat' split) <;> rfl

/-- No ECDSA signature is known without a cache. -/
theorem knowsEcdsa_plain (plain : ctx.cache = none) (sighash key body : List UInt8) :
    ctx.knowsEcdsa sighash key body = false := by simp [knowsEcdsa, plain]

/-- Nor is a Schnorr signature. -/
theorem knowsSchnorr_plain (plain : ctx.cache = none) (sighash key body : List UInt8) :
    ctx.knowsSchnorr sighash key body = false := by simp [knowsSchnorr, plain]

/-- Without a cache the answers are those of the transaction itself. -/
theorem spendChecker_plain (plain : ctx.cache = none) :
    ctx.spendChecker = ctx.toSpendContext.spendChecker := by
  have ecdsa sig key code version := hits_plain plain (.ecdsa sig key code version)
  have schnorr annex ext sig key := hits_plain plain (.schnorr annex ext sig key)
  simp only [hits] at ecdsa schnorr
  simp only [spendChecker, SpendContext.spendChecker, SpendChecker.mk.injEq, and_true]
  exact ⟨by funext sig key code version; simp [checkEcdsa, ecdsa],
    by funext annex ext sig key; simp [checkSchnorrSignature, schnorr]⟩

end CheckContext

end BtcLean.Script
