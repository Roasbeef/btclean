import SailVerifyKeyHashPublish

/-!
  # All verified SINGLE replies reach the interpreter result

  Checked claims:
  * The lifted execution preserves every allowed combination of
    the five service replies and the caller's original continuation.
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

/-- Every handler path reaches the same hash return as the verifier.
Each admitted sequence of replies then has its own paired return
and continuation at the reached EvalScript result. -/
def ThroughResult (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (method : UInt8) (left right : List UInt8) (ok : Bool)
    (next : Word → Word → Word → State → Prop) : Prop :=
  let supplied := caller tx i coin
  @ThroughHandler supplied input.scriptSig.code.val hash sign.data pub.data
    fun ptr address array s =>
      ∃ t w x v p,
        SingleCall tx i coin hash sign.data pub.data method ok ptr address array s t w x ∧
        VerifiedPair encode sig sign.data pub.data left right x v p ok ∧
        ∀ n o, VerifiedRun encode sig sign.data pub.data left right x v p n o ok →
          Verified encode sig sign.data pub.data left right x v p n o ok ∧
          ∃ u z, @Published supplied hash sign.data pub.data ok ptr address array t w o u z ∧
            next ptr address array z

/-- The hash caller retains its images for each parser invocation. -/
theorem SingleCall.images
    (call : SingleCall tx i coin hash signature key method ok ptr address array s t w x) :
    Loaded permissions Images x.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, kept, _⟩ := call
  exact kept

/-- Lifting the original verification continuation adds a paired
path without restricting the admissible responses or the result. -/
theorem throughResult (size : hash.length = 20)
    (run : VerifiedThrough encode sig tx i input coin hash sign pub method left right ok next) :
    ThroughResult encode sig tx i input coin hash sign pub method left right ok next := by
  let supplied := caller tx i coin
  unfold VerifiedThrough at run
  unfold ThroughResult
  dsimp only at run ⊢
  apply (liftHandler size run).extend
  rintro ptr address array s h here ⟨t, w, x, v, p, route, ready, after⟩
  have start := pairedSingle here.2.2.2 route
  refine ⟨t, w, x, v, p, start, ready, ?_⟩
  intro n o actual
  have step := verified start.images actual
  obtain ⟨u, z, release, ret, result, final⟩ := after n o actual
  exact ⟨step, u, z, ⟨release, ret, result, publish step.2.2.1 release ret⟩, final⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.SingleCall.images
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.throughResult

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
