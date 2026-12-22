import BtcLean.Impl.ISA.Spend.KeyHashFlags
import BtcLean.Impl.ISA.RV64.VerifyBackupSelectedDecision
import BtcLean.Impl.ISA.RV64.VerifyBackupRejected

/-!
  # The selected RV64 VerifyScript return on a wrong key hash

  The selected input supplies both pushes. The spent output supplies
  the commitment. Under every choice of hash scratch and every legal
  comparison response the original caller receives the verdict of
  Script on that input.

  Checked claims:
  * The checked execution reaches a public false return and error 11.
  * The selected transaction, flags and witness belong to this invocation.
  * A mismatching hash makes Script reject under the same flags.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags}
  {array ptr address fresh : Word}

open Core.Legacy (image)

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {signature key : Script.Token} {block : BtcLean.Block}

/-- The selected input reaches the actual commitment comparison for
every allowed service response. The saved state at the branch retains
the caller's flags, witness and checker, and the return reports the
specified verdict after both destructors. -/
def RejectsCommitment (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Script.Token) (verdict : Bool) : Prop :=
  let raw := image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := registers flags
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
  ∃ ptr address array fresh s t,
    HashEntry flags sig hash signature key ptr address array fresh s t ∧
    DecisionThrough flags sig hash signature key ptr address array fresh s t (fun _ v =>
      readLE v.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
      readLE v.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
      SavedPair flags v.mem signature.data key.data ∧
      WitnessView permissions v.mem (s.regs 18) empty ∧
      Core.Legacy.Readback.body v.mem (readLE v.mem (r 14 + 8) 8) = tx.body ∧
      (readLE v.mem (r 14 + 20) 4).toNat = i ∧
      ∃ out result, Mismatch flags hash signature.data key.data s v out ∧
        Rejected flags signature.data key.data ptr address array out result ∧
        (result.regs 10 != 0) = verdict)

/-- A key hash mismatch rejects the selected input for every flag
word. The checked RV64 execution reports that verdict and error 11
to the original caller for every admitted digest and comparison reply. -/
theorem rejectCommitment_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash) :
    Script.scriptCheck flags coins i tx = false ∧
      RejectsCommitment flags tx i input coin hash signature key
        (Script.scriptCheck flags coins i tx) := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have clear := Spend.scriptCheck_keyHashReject ordered selected spent rfl lock seq size different
  have reject :=
    Spend.scriptCheck_keyHashFlags_reject flags ordered selected spent seq lock size clear
  obtain ⟨loaded, ptr, address, array, fresh, s, t, entry, decision⟩ :=
    decision_of_weight flags weight member selected seq lock size
  refine ⟨reject, loaded, ptr, address, array, fresh, s, t, entry, ?_⟩
  apply decision.extend
  rintro out w u v done pub pair branch ⟨_, word, bit, copy, view, read, index⟩
  obtain ⟨back, fail⟩ := entry.mismatch seq pub pair branch size different
  obtain ⟨result, path⟩ := fail.finish branch pair (entry.history size done)
    (seq.bounds signature (by simp)).2 (seq.bounds key (by simp)).2 size different
  refine ⟨word, bit, copy, view, read, index, back, result, fail, path, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, no, _⟩ := path
  rw [no, reject]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
