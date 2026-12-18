import SailVerifyKeyHashConstant
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyReached

/-!
  # Resuming the paired checker on missing-output SINGLE

  Checked claims:
  * The checked hash return, measured digest and expected test
    are all on the same caller as the measured key and signature.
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

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {sig pub : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {hash signature key : List UInt8} {ptr address array : Word} {verdict : Bool}
  {s t w x : State}

/-- The script code, returned digest bytes and local signature test
belong to the same paired call at the selected transaction. -/
def SingleCall (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (method : UInt8) (verdict : Bool) (ptr address array : Word) (s t w x : State) : Prop :=
  let supplied := caller tx i coin
  let digest := Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32
  ∃ a b c, signature.getLast? = some method ∧
    @HashSite supplied hash signature key method ptr address array s t w a b c ∧
    SinglePath tx.body i method c x ∧ HashPost c x digest ∧
    SigReturn c x ∧ Loaded permissions Images x.mem ∧
    @CheckerResumed supplied hash signature key ptr address array t.regs w.regs digest x ∧
    ShaReply.argument x.mem (x.regs 10) 32 = digest.bytes ∧ returnedTest x = verdict

/-- The original hash execution yields a paired checker and
a paired final return with the actual 32 bytes at its result. -/
theorem pairedSingle (images : Loaded permissions Images s.mem)
    (run : SingleAt tx i coin hash signature key method verdict ptr address array s t w x) :
    SingleCall tx i coin hash signature key method verdict ptr address array s t w x := by
  let supplied := caller tx i coin
  obtain ⟨a, b, c, last, checker, alloc, copy, call, path, post, resumed, test⟩ := run
  have reached := hashSite images checker alloc copy call
  obtain ⟨ret, kept⟩ := single reached.2.2.2.2.2 path
  exact ⟨a, b, c, last, reached, path, post, ret, kept, resumed, bytes post, test⟩

/-- Every checked handler execution for this missing-output
case resumes the checker at the same selected transaction. -/
theorem reachSingle
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (mode : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i) :
    @ThroughHandler (caller tx i coin) input.scriptSig.code.val hash sig.data pub.data
      fun ptr address array z =>
        ∃ a b c, SingleCall tx i coin hash sig.data pub.data method
          (Script.scriptCheck .none coins i tx) ptr address array z a b c := by
  let supplied := caller tx i coin
  have run := reachSingle_of_weight weight member ordered selected spent seq pk size same shape
    last mode missing
  apply (liftHandler size run).extend
  rintro ptr address array s z here ⟨a, b, u, v, entry, c, facts⟩
  exact ⟨a, b, c, pairedSingle here.2.2.2 ⟨u, v, entry, facts⟩⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.pairedSingle
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.reachSingle

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
