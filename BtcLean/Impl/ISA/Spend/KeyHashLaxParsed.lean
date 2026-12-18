import BtcLean.Impl.ISA.Spend.KeyHashPublicVerdicts
import BtcLean.Impl.ISA.Spend.KeyHashGoResult
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxRegularReturn
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxSingle
import BtcLean.Impl.ISA.X86.VerifyUnlockLaxRegularWitness
import BtcLean.Impl.ISA.X86.VerifyUnlockLaxSingleWitness

/-!
  # Four public returns after a successful lax parse

  Each client handles scalar range checks in its own order.
  The shared observations concern the actual returned states
  on the same input, for every legacy method byte.

  Checked claims:
  * All four callers agree on the Boolean for parsed keys and signatures.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (LaxFields Faithful)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {p q : Nat} {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- The final states carry the btcd runs and the two Core runs
for the signing method selected by the transaction. The Core
parsers measured the same bytes, even when a scalar is invalid. -/
def LaxParsedPaths (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (left right : List UInt8) (p q : Nat)
    (choices : LegacyScratch) (verdict : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  BothGo tx i input hash signature key method verdict ∧
  GoResult tx i input hash signature key method verdict rv x ∧
  if Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
    RV64.VerifySplitFixture.KeyHash.Lax.PublicSingle encode sig tx i input coin hash
      signature key method left right p q verdict ∧
    X86.Verify.SequencePool.KeyHash.PublicLaxSingle encode sig tx i input coin hash
      signature key method left right verdict ∧
    RV64.VerifySplitFixture.KeyHash.Lax.SingleReturn encode sig tx i coin hash
      signature.data key.data method left right p q verdict rc ∧
    X86.Verify.SequencePool.KeyHash.LaxSingleResult encode sig tx i coin hash
      signature.data key.data method left right verdict xc
  else
    RV64.VerifySplitFixture.KeyHash.Lax.PublicRegular encode sig tx i input coin hash
      signature key method left right p q verdict ∧
    X86.Verify.SequencePool.KeyHash.PublicLaxRegular encode sig tx i input coin hash
      signature key method left right verdict ∧
    RV64.VerifySplitFixture.KeyHash.Lax.RegularReturn encode sig tx i coin hash
      signature.data key.data method left right p q verdict rc ∧
    X86.Verify.SequencePool.KeyHash.LaxRegularResult encode sig tx i input coin hash
      signature.data key.data method left right choices verdict xc

/-- With a matching parsed key and two measured lax fields, all
four public return states report the independent Script verdict. -/
theorem agree_lax_parsed_four_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : HasKeyShape key.data) (good : keyParses key.data = true)
    (last : signature.data.getLast? = some method)
    (pair : LaxFields signature.data.dropLast left right p q)
    (choices : LegacyScratch) :
    let ok := scriptCheck .none coins i tx
    ∃ rv x rc xc, LaxParsedPaths encode sig tx i input coin hash signature key method
      left right p q choices ok rv x rc xc ∧ PublicVerdicts tx i input hash ok rv x rc xc := by
  have go := bothGo_of_weight weight member ordered selected spent seq pk size same last
  obtain ⟨rv, x, returned⟩ := go.witness
  by_cases h : Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i
  · have rCore := RV64.VerifySplitFixture.KeyHash.Lax.reachSingle_of_weight rep weight member
      ordered selected spent seq pk size same shape good last h.1 h.2 pair
    have xCore := X86.Verify.SequencePool.KeyHash.reachLaxSingle_of_weight rep weight member
      ordered selected spent seq pk size same shape good last h.1 h.2 pair
    obtain ⟨rc, pathR, result⟩ := rCore.witness
    obtain ⟨xc, pathX, pc, bit, error⟩ := xCore.witness
    refine ⟨rv, x, rc, xc, ⟨go, returned, ?_⟩,
      .ofReturns returned.rvGo returned.xGo returned.nil.2
        (fun ok => (returned.accepted ok).1) (fun ok => (returned.accepted ok).2)
        result pc pathX.restored bit error⟩
    rw [ite_eq_left h]
    exact ⟨rCore, xCore, pathR, pathX⟩
  · have rCore := RV64.VerifySplitFixture.KeyHash.Lax.reachRegular_of_weight rep weight member
      ordered selected spent seq pk size same shape good last h pair
    have xCore := X86.Verify.SequencePool.KeyHash.reachLaxRegular_of_weight rep weight member
      ordered selected spent seq pk size same shape good last h pair
    obtain ⟨rc, pathR, result⟩ := rCore.witness
    obtain ⟨xc, pathX, pc, bit, error⟩ := xCore.witness choices
    refine ⟨rv, x, rc, xc, ⟨go, returned, ?_⟩,
      .ofReturns returned.rvGo returned.xGo returned.nil.2
        (fun ok => (returned.accepted ok).1) (fun ok => (returned.accepted ok).2)
        result pc pathX.restored bit error⟩
    rw [ite_eq_right h]
    exact ⟨rCore, xCore, pathR, pathX⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
