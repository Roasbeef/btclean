import SailExecuteKeyLiteralView

/-!
  # Paired OP_EQUALVERIFY entry across the hash replies

  The equality handler is reached after every hash service response.
  Keep each paired callback and stack transition on the same path
  when observing or extending that entry.

  Checked claims:
  * The weighted spend reaches both measured operands for each
    admitted reply, with a path for every scratch choice.
  * The checked equality client and further paired continuations
    follow from those same paths.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence)
open EngineWitness.KeyHash (verifierMemory)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin} {P Q : State → Prop}

/-- The paired HASH160 result leads to a paired equality handler
entry satisfying the given continuation. -/
def ThroughLiteral (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (next : State → Prop) : Prop :=
  ThroughDigest tx coins i input coin h signature key fun _ t =>
    ∃ v, LiteralPath tx i input h signature key t v ∧ next v

/-- Each permitted choice of scratch reaches the handler with the
same returned digest and paired locking progression. -/
theorem ThroughLiteral.witness (run : ThroughLiteral tx coins i input coin h signature key P)
    (first second third : Memory) :
    ∃ c t v, DigestRun tx coins i input coin h signature key first second third c t ∧
      LiteralPath tx i input h signature key t v ∧ P v := by
  obtain ⟨c, t, seen, v, entered, post⟩ := ThroughDigest.witness run first second third
  exact ⟨c, t, v, seen, entered, post⟩

/-- A proof starting from this paired handler extends the result
for every prior service response. -/
theorem ThroughLiteral.extend (run : ThroughLiteral tx coins i input coin h signature key P)
    (step : ∀ t v, LiteralPath tx i input h signature key t v → P v → Q v) :
    ThroughLiteral tx coins i input coin h signature key Q := by
  apply ThroughDigest.extend run
  rintro _ _ t _ ⟨v, reached, post⟩
  exact ⟨v, reached, step t v reached post⟩

/-- The paired handler entry includes the original checked equality
client at that same selected transaction. -/
theorem ThroughLiteral.client (run : ThroughLiteral tx coins i input coin h signature key P) :
    EngineWitness.KeyHash.EqualDispatchIn
      (verifierMemory tx.body i input input.scriptSig.code.val h)
      i input.scriptSig.code.val h signature key := by
  apply (ThroughDigest.client run).continueWith
  rintro _ _ _ _ ⟨t, back, v, path, _⟩
  obtain ⟨z, w, _, _, ready, _, push, _, _, call⟩ := path.call
  exact ⟨t, z, w, v, back, ready, push, call⟩

/-- A selected spend with two unlocking pushes reaches the paired
OP_EQUALVERIFY handler with the measured HASH160 result and locking
commitment for every prior service response. -/
theorem literal_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    ThroughLiteral tx coins i input coin h signature key
      (fun v => LiteralView v tx.body i (Hash160.hash160 key.data) h) := by
  apply (digest_of_weight weight member selected spent unlock pk size).extend
  intro q c t done _
  obtain ⟨v, path⟩ := done.literal (Spend.TxLimits.of_weight weight member) unlock size
  exact ⟨v, path, path.reads size⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughLiteral.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughLiteral.extend
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughLiteral.client
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.literal_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
