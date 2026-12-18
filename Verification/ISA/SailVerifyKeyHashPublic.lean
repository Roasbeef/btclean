import SailVerifyKeyHashExit

/-!
  # Paired public RV64 verification on missing-output SINGLE

  Checked claims:
  * Every reached crypto reply resumes the actual CHECKSIG caller
    and produces the measured public result on the selected transaction.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

open Core.Legacy (caller)
open Core.SecpParse (Pair32 Faithful)
open BtcLean.Secp256k1

variable {hash signature key left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool}
  {ptr address array : Word} {s t u v w x p n o z : State}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {sign pub : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {next : Word → Word → Word → State → Prop}

/-- The checked handler reaches a paired public return after
every sequence of admissible responses on the selected input. -/
def Public (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (method : UInt8) (left right : List UInt8) (ok : Bool) : Prop :=
  let supplied := caller tx i coin
  ThroughResult encode sig tx i input coin hash sign pub method left right ok
    fun ptr address array z =>
      ∃ final, @PublicExit supplied hash sign.data pub.data ptr address array ok z final

/-- Each paired CHECKSIG result retains the exact image and status
for both subsequent client returns. -/
theorem liftPublic
    (run : let supplied := caller tx i coin
           ThroughResult encode sig tx i input coin hash sign pub method left right ok
             fun ptr address array z =>
               ∃ final, @PairExit supplied hash sign.data pub.data ptr address array ok z final) :
    Public encode sig tx i input coin hash sign pub method left right ok := by
  let supplied := caller tx i coin
  unfold ThroughResult at run
  unfold Public ThroughResult
  dsimp only at run ⊢
  apply ThroughHandler.extend run
  rintro ptr address array s h _ ⟨t, w, x, v, p, start, ready, after⟩
  refine ⟨t, w, x, v, p, start, ready, ?_⟩
  intro n o actual
  obtain ⟨verifiedPath, u, z, result, final, exit⟩ := after n o actual
  exact ⟨verifiedPath, u, z, result, final, pairedExit result.2.2.2.2.2 exit⟩

/-- At a weighted matching input under clear flags, a parseable key
and two full-width in-range scalars select the independent verdict.
SINGLE must refer to a missing output. Every permitted execution
returns that verdict and status zero on true or two on false. -/
theorem publicCall (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i)
    (pair : Pair32 sign.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    Public encode sig tx i input coin hash sign pub method left right
      (Script.scriptCheck .none coins i tx) :=
  liftPublic (resultCall rep weight member ordered selected spent seq pk size same shape good
    last single missing pair first second lo hi)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.liftPublic
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.publicCall

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
