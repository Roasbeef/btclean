import BtcLean.Impl.ISA.RV64.VerifyZeroKeySigCall
import BtcLean.Impl.ISA.RV64.VerifyZeroKeySelectedDecision

/-!
  # The selected RV64 empty-key CHECKSIG call

  The caller installs the transaction and witness. We observe both
  again after CHECKSIG has taken its actual call edge.

  Checked claims:
  * Every admitted reply on the matching commitment takes the
    helper call with the selected body, input index and witness.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifyWitness (fill sp)
open Verify

open Core.SequencePool (headers payload)
open BtcLean.Script (Flags)
open KeyHash (VectorAfterPair Decided VectorEqualSuccess VectorEntered VectorAtSigCall SigContext)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s t u v w z out call y result : State} {sig hash xs : List UInt8}
  {signature : Script.Token} {op : UInt8} {flags : Flags}

/-- A proof about the actual CHECKSIG entry extends the continuation
for every completed hash and comparison. -/
theorem ZeroKeyCheckSigThrough.extend {before after : State → State → State → Prop}
    (path : ZeroKeyCheckSigThrough flags sig hash signature s t before)
    (step : ∀ out w z,
      NullDigestReturn flags signature.data [] (firstPtr signature.data) 0 (headers 4) 0 t out →
      ZeroKeyPublished flags hash signature.data s t out w →
      VectorEntered hash [(firstPtr signature.data, signature.data), (0, [])] (headers 4) 4 4
        (0x10000 + 25) 172 2240 z (lockingFrame flags s w) →
      before out w z → after out w z) :
    ZeroKeyCheckSigThrough flags sig hash signature s t after := by
  unfold ZeroKeyCheckSigThrough at path ⊢
  apply path.extend
  rintro out w _ _ done pub _ _ ⟨y, z, pass, trace, start, prior⟩
  exact ⟨y, z, pass, trace, start, step out w z done pub start prior⟩

open Core.Legacy (image)


variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {block : BtcLean.Block}

omit supplied in
/-- If HASH160 of the empty key matches, all admitted service replies
reach EvalChecksig with the selected transaction, input and witness. -/
theorem zeroKeySigCall_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (eq : Hash160.hash160 [] = hash) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let r := registers flags
    let caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
    ∃ s t,
      ZeroKeyHashEntry (supplied := caller) flags sig hash signature s t ∧
      ZeroKeyCheckSigThrough (supplied := caller) flags sig hash signature s t
        (fun _ w z => ∃ call,
          ZeroKeySigCall (supplied := caller) flags hash signature.data s w z call ∧
          WitnessView permissions call.mem (s.regs 18) empty ∧
          Core.Legacy.Readback.body call.mem (readLE call.mem (r 14 + 8) 8) = tx.body ∧
          (readLE call.mem (r 14 + 20) 4).toNat = i) := by
  intro raw empty sig pk r caller
  have limits := Spend.TxLimits.of_weight weight member
  obtain ⟨load, s, t, h, view, prior⟩ :=
    zeroKeyHashSelected flags limits selected seq lock size
  refine ⟨load, s, t, h, ?_⟩
  apply (h.checkSig seq size eq).extend
  intro out w z done pub start _
  obtain ⟨call, invoked⟩ := h.invoke seq size pub start
  exact ⟨call, invoked, pub.selected h done invoked.kept limits selected view prior⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
