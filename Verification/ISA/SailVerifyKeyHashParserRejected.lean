import SailVerifyKeyHashParserFailure

/-!
  # A failed parse reaches the public false return

  Checked claims:
  * Failed SEC1 and malformed DER each retain the
    original signing route and all actual replies before
    the measured false exit under clear flags.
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

/-- Each reached parse rejection produces the paired public false
result. A response sequence must exist for this same caller. -/
def Rejected (encode : Point → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) : Prop :=
  let supplied := caller tx i coin
  key.data.length ≤ 65 ∧ Through tx i coin input hash token key method false
    fun ptr address array t w x =>
      RejectsParse encode token.data key.data x ∧
      ∀ v p o, ParseRejection encode token.data key.data x v p o →
        Failed encode token.data key.data x v p o ∧
        ∃ final, @Exit supplied hash token.data key.data false ptr address array t w o final

/-- For every method a failed public key or malformed signature
on the matched input yields a paired false return. These exits
need no representation assumption for an ECDSA result. -/
theorem rejectCall (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (bad : Spend.keyParses key.data = false ∨ Der.parseLax token.data.dropLast = none) :
    Script.scriptCheck .none coins i tx = false ∧
    Rejected encode tx i coin input hash token key method := by
  let supplied := caller tx i coin
  have failed : Spend.keyParses key.data = false ∨
      Spend.signatureParses token.data.dropLast = false :=
    bad.imp_right fun none => by simp [Spend.signatureParses, none]
  have verdict := Spend.scriptCheck_failedParse ordered selected spent seq pk size failed
  refine ⟨verdict, by have := keyCopyLength shape; omega, ?_⟩
  rw [← verdict]
  apply branches weight member ordered selected spent seq pk size same shape last
  intro ptr address array t w x ready
  rw [verdict] at ready ⊢
  obtain ⟨start, images, _, _, finish⟩ := ready
  refine ⟨Lax.rejectParse start encode size shape (seq.bounds token (by simp)).2 bad, ?_⟩
  intro v p o run
  obtain ⟨both, kept⟩ := failure images run
  have zero := run.2.2.1
  exact ⟨both, finish run.1 kept zero.pc zero.restored zero.frame zero.result⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.rejectCall

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
