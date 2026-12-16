import BtcLean.Impl.ISA.X86.VerifyUnlockRegularRejection
import BtcLean.Impl.ISA.X86.VerifyUnlockLaxParsed

/-!
  # Malformed x86-64 signatures under regular signing methods

  The actual version and hash calls use the selected transaction.
  Their return carries the same shortened signature to both parsers.

  Checked claims:
  * Every scratch choice and admitted reply leads to the same
    public rejection as the independent Script test.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {v u t d ctor back call s r y : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {size : hash.length = 20} {choices : LegacyScratch} {block : BtcLean.Block}
  {encode : Point → Vector UInt8 64}
  {sign pub : Script.Token} {coins : List Coin} {method : UInt8}

open BtcLean.Secp256k1.Der (parseLax)

/-- Under regular signing, a syntax failure on the original operand
yields the same checked public rejection as Script. -/
theorem rejectLaxRegular_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data)
    (last : sign.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (bad : parseLax sign.data.dropLast = none) :
    Script.scriptCheck .none coins i tx = false ∧
      RejectsRegular encode tx i input coin hash sign pub method
        (Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  have failed := Spend.scriptCheck_failedParse ordered selected spent seq pk size
    (.inr (by simp [Spend.signatureParses, bad]))
  refine ⟨failed, failed, selected, size, ?_⟩
  apply (reachLegacyRegular_of_weight weight member ordered selected spent seq pk size same
    shape last regular).extend
  intro array ptr address fresh invoked result v run before u site released
  rintro ⟨t, d, ctor, back, call, decision, entered, replies⟩
  refine ⟨t, d, ctor, back, call, decision, entered, ?_⟩
  intro choices
  obtain ⟨available, all⟩ := replies choices
  refine ⟨available, ?_⟩
  intro s reply
  obtain ⟨r, y, route, agree⟩ := all s reply
  have bound := (seq.bounds sign (by simp)).2
  have resumed := route.resume
  obtain ⟨k, parsed⟩ := resumed.malformedVerified size bound shape bad encode
  exact ⟨r, y, k, route, agree, parsed,
    resumed.publicAfter site.prior size bound shape _⟩

/-- Each scratch family supplies a checked rejection
with zero result and status two at the original caller. -/
theorem existsLaxRegularRejection_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data)
    (last : sign.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (bad : parseLax sign.data.dropLast = none)
    (choices : LegacyScratch) :
    ∃ out, RegularRejection encode tx i input coin hash sign.data pub.data method choices out ∧
      out.pc = 0x5000 ∧ out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2 ∧
      Script.scriptCheck .none coins i tx = false := by
  obtain ⟨failed, path⟩ := rejectLaxRegular_of_weight encode weight member ordered selected spent
    seq pk size same shape last regular bad
  rw [failed] at path
  obtain ⟨out, answered⟩ := path.witness choices
  exact ⟨out, answered, answered.result.1, answered.result.2.1, answered.result.2.2, failed⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
