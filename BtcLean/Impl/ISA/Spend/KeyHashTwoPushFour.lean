import BtcLean.Impl.ISA.Spend.KeyHashTwoPushSingle
import BtcLean.Impl.ISA.Spend.KeyHashTwoPushRegular

/-!
  # The four public P2PKH returns for any legacy hash byte

  The input index and the actual final signature byte select
  between regular signing and the missing-output SINGLE rule.
  Every key hash mismatch and every unusable key is included.

  Checked claims:
  * The four returned states expose the same selected-input Script decision.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (StrictFields Faithful)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {p q : Nat} {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- The transaction and the signature byte determine which Core
signing path must reach the same verdict as both btcd calls. -/
def CheckedKeyPaths (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (choices : LegacyScratch) :
    Bool → Btcd.RiscV.State → X86.State → Btcd.RiscV.State → X86.State → Prop :=
  if Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
    SingleKeyPaths encode sig tx i input coin hash signature key method
  else
    RegularKeyPaths encode sig tx i input coin hash signature key method choices

/-- For two nonempty pushes and any method byte, each public return
gives the clear-flags Script verdict on the selected input. Only a
matching parsed key with a nonempty signature body needs strict DER. -/
theorem agree_two_push_four_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (body : Hash160.hash160 key.data = hash → keyParses key.data = true →
      signature.data.dropLast ≠ [] → Der.isStrict signature.data.dropLast = true) :
    let ok := scriptCheck .none coins i tx
    ∃ method, signature.data.getLast? = some method ∧
      ∀ choices : LegacyScratch, ∃ rv x rc xc, TwoPushPaths tx i input hash signature key
        (CheckedKeyPaths encode sig tx i input coin hash signature key method choices)
        ok rv x rc xc ∧ FourObserved hash key ok rv x rc xc := by
  have ne : signature.data ≠ [] := List.ne_nil_of_length_pos (seq.bounds signature (by simp)).1
  have last := List.getLast?_eq_some_getLast ne
  refine ⟨_, last, ?_⟩
  intro choices
  unfold CheckedKeyPaths
  split
  · rename_i missing
    exact agree_single_two_push_four_of_weight rep weight member ordered selected spent seq pk
      size last missing.1 missing.2 body
  · rename_i regular
    exact agree_regular_two_push_four_of_weight rep weight member ordered selected spent seq pk
      size last regular body choices

end BtcLean.Impl.ISA.Spend.KeyHashFixture
