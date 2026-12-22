import BtcLean.Impl.ISA.RV64.VerifyBackupDecisionThrough
import BtcLean.Impl.ISA.RV64.VerifyBackupCallerReads
import BtcLean.Impl.ISA.RV64.VerifyBackupHashSelected

/-!
  # The RV64 EQUALVERIFY branch on the selected spend

  Observe the returned transaction and input index after the two
  operand releases and the stores that publish the Boolean.

  Checked claims:
  * The branch PC is selected by the hash of the original public key.
  * The original flag word, P2SH bit, optional copy and witness survive.
  * The checker still names the transaction body and selected input.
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
  {signature key : Script.Token} {block : BtcLean.Block}

/-- On a weight-bounded transaction every admissible digest and
comparison reply reaches the corresponding EQUALVERIFY branch with
the same checker, selected input, flags, saved stack and witness. -/
theorem decision_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let r := registers flags
    let caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
    ∃ ptr address array fresh s t,
      HashEntry (supplied := caller) flags sig hash signature key ptr address array fresh s t ∧
      DecisionThrough (supplied := caller) flags sig hash signature key ptr address array fresh s t
        (fun _ v =>
          v.pc = KeyHash.decisionTarget (decide (Hash160.hash160 key.data = hash)) ∧
          readLE v.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
          readLE v.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
          SavedPair flags v.mem signature.data key.data ∧
          WitnessView permissions v.mem (s.regs 18) empty ∧
          Core.Legacy.Readback.body v.mem (readLE v.mem (r 14 + 8) 8) = tx.body ∧
          (readLE v.mem (r 14 + 20) 4).toNat = i) := by
  intro raw empty sig pk r caller
  have limits := Spend.TxLimits.of_weight weight member
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172]) : List UInt8).length ≤ 10000 :=
    by simp [size]
  obtain ⟨load, ptr, address, array, fresh, s, t, h, _, _, _, _, view, _⟩ :=
    hash_of_weight flags weight member selected seq lock size
  refine ⟨load, ptr, address, array, fresh, s, t, h, ?_⟩
  apply (h.decision seq size).extend
  intro out w u v done pub pair branch _
  obtain ⟨_, _, frame, _⟩ := decisionCaller pair branch
  have before := entry raw empty flags (seq.pairLength.trans (by decide)) small
  have prior := protectedTransaction (t := t) (flags := flags)
    (h.lock.copiedReads (t := t) h.prior)
  have held : Tokenizer.Keeps Core.Legacy.region raw v.mem :=
    fun a ha => (frame.transaction a ha).trans ((pub.transaction done a ha).trans
      ((prior a ha).trans (before.keep a ha)))
  obtain ⟨args, fields⟩ := Core.Legacy.fields limits selected held
  obtain ⟨read, index⟩ := Core.Legacy.Readback.readChecker (tx := tx) args fields limits
    (List.getElem?_eq_some_iff.mp selected).choose
  have saved := frame.saved pub.saved (seq.bounds signature (by simp)).2
    (seq.bounds key (by simp)).2
  have control : readLE v.mem (child sp + 56) 8 = readLE u.mem (child sp + 56) 8 := by
    apply branch.read <;> exact away (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, word, _⟩ := pair.2.2.2.2.2.control
  exact ⟨branch.2.1, control.trans (word.trans (masks flags).1),
    frame.bit.trans (pub.bit.trans (masks flags).2.2.2.2.1), saved,
    frame.witness h.lock.witness (pub.witness h done view), read, index⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
