import BtcLean.Impl.ISA.X86.VerifyUnlockDisposeWitness
import BtcLean.Impl.ISA.X86.VerifyUnlockLaxParsed

/-!
  # Malformed x86-64 signatures after the missing-output SINGLE branch

  The parser uses the same shortened signature as the independent
  Script test, even when the digest is the constant one.

  Checked claims:
  * A malformed signature reaches the original checked false return
    for every permitted public-key and initialization reply.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

set_option maxRecDepth 65536

variable {hash : List UInt8} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8}

open BtcLean.Secp256k1 (Point)

variable {block : BtcLean.Block} {coins : List Coin} {sigToken keyToken : Script.Token}
  {encode : Point → Vector UInt8 64} {verdict : Bool}

open BtcLean.Secp256k1.Der (parseLax)

/-- A missing SINGLE output followed by a malformed signature gives
a public rejection matching the selected Script check. -/
theorem rejectLaxSingle_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data)
    (last : sigToken.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i)
    (bad : parseLax sigToken.data.dropLast = none) :
    Script.scriptCheck .none coins i tx = false ∧
      RejectsSingle encode tx i input coin hash sigToken keyToken method
        (Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  have failed := Spend.scriptCheck_failedParse orderedCoins selected spent seq pk size
    (.inr (by simp [Spend.signatureParses, bad]))
  refine ⟨failed, ?_⟩
  apply (reachLegacySingle_of_weight weight member orderedCoins selected spent seq pk size
    same good last single missing).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨t, d, y, route, agreement⟩
  have bound := (seq.bounds sigToken (by simp)).2
  obtain ⟨k, parsed⟩ := route.malformedVerified size bound good bad encode
  refine ⟨t, d, y, k, route, parsed, ?_⟩
  rw [failed]
  exact route.reject site.prior size bound good

open BtcLean.Impl.Btcd.RiscV (readLE)

/-- A witnessed missing-output SINGLE return supplies a checked rejection
with zero result and status two at the original caller. -/
theorem existsLaxSingleRejection_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data)
    (last : sigToken.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i)
    (bad : parseLax sigToken.data.dropLast = none) :
    ∃ out, SingleRejection encode tx i coin hash sigToken.data keyToken.data method out ∧
      out.pc = 0x5000 ∧ out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2 ∧
      Script.scriptCheck .none coins i tx = false := by
  obtain ⟨failed, path⟩ := rejectLaxSingle_of_weight encode weight member orderedCoins selected
    spent seq pk size same good last single missing bad
  rw [failed] at path
  obtain ⟨out, answered⟩ := path.witness
  exact ⟨out, answered, answered.result.1, answered.result.2.1, answered.result.2.2, failed⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
