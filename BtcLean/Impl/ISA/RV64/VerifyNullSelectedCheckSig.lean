import BtcLean.Impl.ISA.RV64.VerifyNullHashSelected
import BtcLean.Impl.ISA.RV64.VerifyNullObserved
import BtcLean.Impl.ISA.RV64.VerifyNullCheckSig
import BtcLean.Impl.ISA.RV64.VerifyNullReturnState

/-!
  # The selected RV64 CHECKSIG entry after OP_0

  Checked claims:
  * A matching public key reaches the CHECKSIG handler with a null signature.
  * The return frame, saved stack, witness, transaction and input index survive every reply.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {hash : List UInt8}
  {key : Script.Token} {block : BtcLean.Block}

/-- Every matching key after OP_0 reaches CHECKSIG with
the same flags, checker, saved stack and witness under all permitted replies. -/
theorem nullCheckSig_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val key)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (eq : Hash160.hash160 key.data = hash) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let r := registers flags
    let caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
    ∃ array fresh s t,
      NullHashEntry (supplied := caller) flags sig hash key array fresh s t ∧
      NullCheckSigThrough (supplied := caller) flags sig hash key array fresh s t
        (fun _ _ v =>
          v.pc = EvalImages.coreRV64EvalScriptBase + 2240 ∧
          NullReturnState flags key.data s v.mem ∧
          readLE v.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
          readLE v.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
          SavedNullPair flags v.mem key.data ∧
          WitnessView permissions v.mem (s.regs 18) empty ∧
          Core.Legacy.Readback.body v.mem (readLE v.mem (r 14 + 8) 8) = tx.body ∧
          (readLE v.mem (r 14 + 20) 4).toNat = i) := by
  intro raw empty sig pk r caller
  have limits := Spend.TxLimits.of_weight weight member
  obtain ⟨load, array, fresh, s, t, h, view, prior⟩ :=
    nullHashSelected flags limits selected seq lock size
  refine ⟨load, array, fresh, s, t, h, ?_⟩
  apply (h.checkSig seq size eq).extend
  intro out w v done pub start _
  have active := start.2.2.2.2.2
  obtain ⟨_, _, _, caller, _⟩ := active.caller
  have frame : LockKept w.mem v.mem := caller.2
  have saved := h.returnState (v := v) seq pub frame
  obtain ⟨_, _, _, _, _, _, _, _, word, _⟩ := active.control
  exact ⟨start.1, saved, word.trans (masks flags).1, saved.bit.trans (masks flags).2.2.2.2.1,
    saved.copy, pub.selected h done frame limits selected view prior⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
