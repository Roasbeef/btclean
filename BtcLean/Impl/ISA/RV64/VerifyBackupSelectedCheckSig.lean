import BtcLean.Impl.ISA.RV64.VerifyBackupCheckSig
import BtcLean.Impl.ISA.RV64.VerifyBackupSelectedDecision
import BtcLean.Impl.ISA.RV64.VerifyBackupCallerReads
import BtcLean.Impl.ISA.RV64.VerifyBackupHashSelected

/-!
  # The selected RV64 locking path enters CHECKSIG

  After a matching EQUALVERIFY the next reader advances to byte 25.
  Recover the checker inputs from the resulting handler state.

  Checked claims:
  * All replies reach the actual handler with both unlocking items.
  * The flag word, optional copy, witness and two caller frames survive.
  * The checker still names the selected transaction and input.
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

/-- Every matching key in the selected spend reaches CHECKSIG with
the same flags, checker, saved stack and witness under all permitted replies. -/
theorem checkSig_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (eq : Hash160.hash160 key.data = hash) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let r := registers flags
    let caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
    ∃ ptr address array fresh s t,
      HashEntry (supplied := caller) flags sig hash signature key ptr address array fresh s t ∧
      CheckSigThrough (supplied := caller) flags sig hash signature key ptr address array fresh s t
        (fun _ _ v =>
          v.pc = EvalImages.coreRV64EvalScriptBase + 2240 ∧
          ReturnState flags signature.data key.data s v.mem ∧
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
  apply (h.checkSig seq size eq).extend
  intro out w v done pub start _
  have active := start.2.2.2.2.2
  obtain ⟨_, _, _, caller, _⟩ := active.caller
  have frame : LockKept w.mem v.mem := caller.2
  have saved := h.returnState (v := v) seq pub frame
  have before := entry raw empty flags (seq.pairLength.trans (by decide)) small
  have prior := protectedTransaction (t := t) (flags := flags)
    (h.lock.copiedReads (t := t) h.prior)
  have held : Tokenizer.Keeps Core.Legacy.region raw v.mem :=
    fun a ha => (frame.transaction a ha).trans ((pub.transaction done a ha).trans
      ((prior a ha).trans (before.keep a ha)))
  obtain ⟨args, fields⟩ := Core.Legacy.fields limits selected held
  obtain ⟨read, index⟩ := Core.Legacy.Readback.readChecker (tx := tx) args fields limits
    (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨_, _, _, _, _, _, _, _, word, _⟩ := active.control
  exact ⟨start.1, saved, word.trans (masks flags).1, saved.bit.trans (masks flags).2.2.2.2.1,
    saved.copy, frame.witness h.lock.witness (pub.witness h done view), read, index⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
