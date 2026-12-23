import BtcLean.Impl.ISA.RV64.VerifyZeroKeyHashSelected
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyObserved
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyDecisionFrame

/-!
  # The selected RV64 EQUALVERIFY branch with an empty key

  Checked claims:
  * Every permitted digest and comparison reply reaches the branch selected by the key.
  * Both selector settings preserve the exact saved stack and consensus flags.
  * The witness comparison, transaction body and input index refer to the same spend.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {hash : List UInt8}
  {signature : Script.Token} {op : UInt8} {block : BtcLean.Block}

/-- On a weight-bounded transaction every admissible digest and
comparison reply with an empty key reaches the corresponding EQUALVERIFY branch with
the same checker, selected input, flags, saved stack and witness. -/
theorem zeroKeyDecision_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let r := registers flags
    let caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
    ∃ s t,
      ZeroKeyHashEntry (supplied := caller) flags sig hash signature s t ∧
      ZeroKeyDecisionThrough (supplied := caller) flags sig hash signature s t
        (fun _ v =>
          v.pc = KeyHash.decisionTarget (decide (Hash160.hash160 [] = hash)) ∧
          readLE v.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
          readLE v.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
          SavedZeroKey flags v.mem signature.data ∧
          WitnessView permissions v.mem (s.regs 18) empty ∧
          Core.Legacy.Readback.body v.mem (readLE v.mem (r 14 + 8) 8) = tx.body ∧
          (readLE v.mem (r 14 + 20) 4).toNat = i) := by
  intro raw empty sig pk r caller
  have limits := Spend.TxLimits.of_weight weight member
  obtain ⟨load, s, t, h, view, prior⟩ :=
    zeroKeyHashSelected flags limits selected seq lock size
  refine ⟨load, s, t, h, ?_⟩
  apply (h.decision seq size).extend
  intro out w u v done pub pair branch _
  obtain ⟨_, _, frame, _⟩ := decisionCallerZeroKey pair branch
  have control : readLE v.mem (child sp + 56) 8 = readLE u.mem (child sp + 56) 8 := by
    apply branch.read <;> exact away (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, word, _⟩ := pair.2.2.2.2.2.control
  exact ⟨branch.2.1, control.trans (word.trans (masks flags).1),
    frame.bit.trans (pub.bit.trans (masks flags).2.2.2.2.1),
    frame.savedZeroKey pub.saved (Spend.ZeroKeyPush.pair_iff.mp seq).2.2.2.1,
    pub.selected h done frame limits selected view prior⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
