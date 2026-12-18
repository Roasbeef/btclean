import SailVerifyKeyHashParserAccepted

/-!
  # Public verification of every parsed signature

  Checked claims:
  * Every terminal byte uses the actual regular or SINGLE
    hash entry. All lax fields, even oversized values,
    then take the paired verifier and public returns.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open BtcLean.Secp256k1
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.Legacy (caller)
open Core.SequencePool (headers payload)
open BtcLean.Secp256k1
open Core.SecpParse (LaxFields Faithful)
open VerifySplitFixture.KeyHash.LegacyWriter
open Script.Sighash (isSingle)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8} {token key : Script.Token}
  {hash signature bytes left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool} {pad skip : Nat}
  {ptr address array : Word} {s t w x a v p n o z final entry : State}
  {size : hash.length = 20}

/-- The selected hash path and every subsequent service response
are paired up to the public status of this parsed input. -/
def Public (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) (ok : Bool) : Prop :=
  ∃ left right pad skip, LaxFields token.data.dropLast left right pad skip ∧
    Through tx i coin input hash token key method ok
      (@Accepted (caller tx i coin) encode sig hash token.data key.data left right pad skip ok)

/-- On a weighted input with a matching parseable key, every
lax DER parse reaches a paired public check for the original
method, with no restriction on the two decoded scalars. -/
theorem publicCall {r value : Nat} (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (good : Spend.keyParses key.data = true)
    (parsed : Der.parseLax token.data.dropLast = some (r, value)) :
    Public encode sig tx i coin input hash token key method
      (Script.scriptCheck .none coins i tx) := by
  obtain ⟨left, right, pad, skip, pair⟩ := Core.SecpParse.laxFields_of_parse parsed
  refine ⟨left, right, pad, skip, pair, ?_⟩
  apply branches weight member ordered selected spent seq pk size same shape last
  intro ptr address array t w x ready
  exact accept rep ready size shape (seq.bounds token (by simp)).2 good pair

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.publicCall

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
