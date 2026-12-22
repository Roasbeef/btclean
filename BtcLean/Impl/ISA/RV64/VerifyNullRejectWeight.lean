import BtcLean.Impl.ISA.RV64.VerifyNullSelectedDecision
import BtcLean.Impl.ISA.RV64.VerifyNullRejected
import BtcLean.Impl.ISA.Spend.KeyHashEmptySignature

/-!
  # The selected RV64 mismatch return after OP_0

  Checked claims:
  * All admissible hash and comparison responses lead to error 11 and the Script verdict.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t u v w out result : State} {sig hash : List UInt8} {flags : Flags}
  {array fresh : Word}
open Core.Legacy (image)
variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {key : Script.Token} {block : BtcLean.Block}

/-- The selected input reaches the actual commitment comparison for
every allowed service response. The saved state at the branch retains
the caller's flags, witness and checker, and the return reports the
specified verdict after both destructors. -/
def NullRejectsCommitment (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (key : Script.Token) (verdict : Bool) : Prop :=
  let raw := image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := registers flags
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
  ∃ array fresh s t,
    NullHashEntry flags sig hash key array fresh s t ∧
    NullDecisionThrough flags sig hash key array fresh s t (fun _ v =>
      readLE v.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
      readLE v.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
      SavedNullPair flags v.mem key.data ∧
      WitnessView permissions v.mem (s.regs 18) empty ∧
      Core.Legacy.Readback.body v.mem (readLE v.mem (r 14 + 8) 8) = tx.body ∧
      (readLE v.mem (r 14 + 20) 4).toNat = i ∧
      ∃ out result, NullMismatch flags hash key.data s v out ∧
        NullRejected flags key.data array out result ∧
        (result.regs 10 != 0) = verdict)

/-- A key hash mismatch rejects the empty signature spend for every flag
word. The checked RV64 execution reports that verdict and error 11
to the original caller for every admitted digest and comparison reply. -/
theorem nullRejectCommitment_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val key)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash) :
    Script.scriptCheck flags coins i tx = false ∧
      NullRejectsCommitment flags tx i input coin hash key
        (Script.scriptCheck flags coins i tx) := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have reject := Spend.scriptCheck_keyHashEmptySignature flags ordered selected spent seq lock size
  obtain ⟨loaded, array, fresh, s, t, entry, decision⟩ :=
    nullDecision_of_weight flags weight member selected seq lock size
  refine ⟨reject, loaded, array, fresh, s, t, entry, ?_⟩
  apply decision.extend
  rintro out w u v done pub pair branch ⟨_, word, bit, copy, view, read, index⟩
  obtain ⟨back, fail⟩ := entry.mismatch seq pub pair branch size different
  obtain ⟨result, path⟩ := fail.finish branch pair (entry.history size done)
    seq.bounds.2 size different
  refine ⟨word, bit, copy, view, read, index, back, result, fail, path, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, no, _⟩ := path
  rw [no, reject]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
