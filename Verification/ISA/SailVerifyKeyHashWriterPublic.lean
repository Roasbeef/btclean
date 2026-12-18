import SailVerifyKeyHashWriterResume

/-!
  # A paired public caller after regular legacy signing

  Checked claims:
  * Every admitted writer and ECDSA reply on the measured
    full-width pair path reaches the original public caller
    with the independent Script verdict and script status.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open VerifySplitFixture.KeyHash.LegacyWriter
open VerifySplitFixture.KeyHash.LegacyWriter.Modes
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.Legacy (caller)
open BtcLean.Secp256k1
open Core.SecpParse (Pair32 Faithful)

variable {hash signature bytes left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool}
  {ptr address array : Word} {s t u v w x p n o z entry : State}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {token key : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {size : hash.length = 20} {after : Continuation}

/-- All SHA responses for this signing call continue through the
same checker and every admitted parse and verification run. -/
def Public (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) (left right : List UInt8) (ok : Bool) : Prop :=
  let supplied := caller tx i coin
  ∃ size : hash.length = 20,
    ThroughHash tx i coin input hash token key method size ok fun ptr address array _ t w _ x =>
      ∃ v p, VerifiedPair encode sig token.data key.data left right x v p ok ∧
        ∀ n o, VerifiedRun encode sig token.data key.data left right x v p n o ok →
          Verified encode sig token.data key.data left right x v p n o ok ∧
          ∃ u z final, @Published supplied hash token.data key.data ok ptr address array t w o u z ∧
            @PublicExit supplied hash token.data key.data ptr address array ok z final

/-- A parseable key and two unpadded full-width in-range scalars
on a weighted matching regular spend lead to paired public returns
with the independent clear-flags verdict for each allowed reply. -/
theorem publicCall (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (good : Spend.keyParses key.data = true)
    (last : token.data.getLast? = some method)
    (regular : ¬ (Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (pair : Pair32 token.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    Public encode sig tx i input coin hash token key method left right
      (Script.scriptCheck .none coins i tx) := by
  let supplied := caller tx i coin
  refine ⟨size, ?_⟩
  apply resume weight member ordered selected spent seq pk size same shape last regular
  intro ptr address array s t w entry x origin result
  obtain ⟨a, b, _, _, _, call⟩ := origin.2.1.path
  obtain ⟨pos, bound⟩ := seq.bounds token (by simp)
  have start := result.2.2.1.resume call size shape bound
  obtain ⟨v, p, parsed⟩ := start.parsePair rep size shape bound good pair first second lo hi
  have checkedPair := parsed.verified rep start size shape pair
  rw [result.2.2.2.2] at checkedPair
  refine ⟨v, p, checkedPair, ?_⟩
  intro n o actual
  have checkedPath := verified result.2.1 actual
  have back := checkedPath.1
  exact ⟨checkedPath, origin.finish result size shape pos bound checkedPair.1.1
    checkedPath.2.2.1 back.pc back.restored back.frame back.result⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.publicCall

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
