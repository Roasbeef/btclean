import BtcLean.Impl.ISA.Spend.KeyHashAllCore

/-!
  # Agreement of both Core binaries on a parsed SIGHASH_ALL spend

  The hypotheses describe the common spend and the encoding of
  the crypto objects. Neither digest nor verification result is
  supplied by the caller. The independent Script check fixes both
  the successful and unsuccessful outcomes.

  Checked claims:
  * Both Core paths return the same clear-flags Script verdict.
  * The two public registers and error words have matching witnesses.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (Pair32 Faithful)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- For a matching parsed key and two full-width in-range fields
with nonzero initial bytes, both Core binaries return the independent
verdict on the selected method-one input. Both admit actual returns. -/
theorem agree_all_pair_core_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (good : keyParses key.data = true)
    (last : signature.data.getLast? = some 1)
    (pair : Pair32 signature.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    let ok := scriptCheck .none coins i tx
    CoreAllRuns encode sig tx i input coin hash signature key left right ok ∧
      CoreAllReadbacks encode sig tx i input coin hash signature key left right ok := by
  have shape := parsedShape good
  have runs : CoreAllRuns encode sig tx i input coin hash signature key left right
      (scriptCheck .none coins i tx) :=
    ⟨RV64.VerifySplitFixture.KeyHash.LegacyWriter.reachPublicAll_of_weight rep weight member
      ordered selected spent seq pk size same shape good last pair first second lo hi,
     X86.Verify.SequencePool.KeyHash.reachPublicAll_of_weight rep weight member ordered selected
      spent seq pk size same shape good last pair first second lo hi⟩
  exact ⟨runs, runs.witness⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
