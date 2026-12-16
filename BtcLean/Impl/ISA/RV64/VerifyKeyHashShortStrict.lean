import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortAll
import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortSingle
import BtcLean.Impl.ISA.Spend.KeyHashShortFields

/-!
  # Strict DER suffices for both RV64 signing paths

  The independent strict decoder supplies the two field widths,
  values and initial zero counts. The caller also supplies evidence
  that both scalars pass the independent range check.

  Checked claims:
  * No additional field shape or length assumptions are needed.
  * Both public returns have witnesses on their respective signing paths.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}

open Core.SecpParse (Pair32 Faithful keyCode compactField_value)
variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}

open Core.Legacy (caller)
open VerifySequenceFixture (regs)
open LegacyWriter (AfterVerifier HashCaller MessagePost)
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {method : UInt8}
  {coins : List Coin} {block : BtcLean.Block} {sign pub : Script.Token}
  {x z p entry final : State}

open Spend.KeyHashFixture (shortPair_of_strict)


/-- A strict signature that parses and a matching parsed key suffice
to reach the public verdict on the ordinary SIGHASH_ALL path. The
same measured fields witness the returned Boolean and status. -/
theorem reachStrictAll_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some 1)
    (strict : Der.isStrict sign.data.dropLast = true)
    (passed : Spend.signatureParses sign.data.dropLast = true) :
    let value := Script.scriptCheck .none coins i tx
    ∃ a b p q, ShortPair sign.data.dropLast a b p q ∧
      PublicAll encode sig tx i input coin hash sign pub a b p q value ∧
      ∃ final, AllReturn encode sig tx i coin hash sign.data pub.data a b p q
        value final ∧ Readback value final := by
  obtain ⟨a, b, p, q, pair, lo, hi⟩ := shortPair_of_strict strict passed
  have path := reachAll_of_weight rep weight member ordered selected spent seq pk size same
    shape good last pair lo hi
  exact ⟨a, b, p, q, pair, path, path.witness⟩

/-- A strict signature that parses and a matching parsed key suffice
to reach the public verdict on the missing-output SINGLE path. The
same measured fields witness the returned Boolean and status. -/
theorem reachStrictSingle_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i)
    (strict : Der.isStrict sign.data.dropLast = true)
    (passed : Spend.signatureParses sign.data.dropLast = true) :
    let value := Script.scriptCheck .none coins i tx
    ∃ a b p q, ShortPair sign.data.dropLast a b p q ∧
      PublicSingle encode sig tx i input coin hash sign pub method a b p q value ∧
      ∃ final, SingleReturn encode sig tx i coin hash sign.data pub.data method a b p q
        value final ∧ Readback value final := by
  obtain ⟨a, b, p, q, pair, lo, hi⟩ := shortPair_of_strict strict passed
  have path := reachSingle_of_weight rep weight member ordered selected spent seq pk size same
    shape good last single missing pair lo hi
  exact ⟨a, b, p, q, pair, path, path.witness⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
