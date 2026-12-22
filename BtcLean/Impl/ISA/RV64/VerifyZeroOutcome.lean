import BtcLean.Impl.ISA.RV64.VerifyZeroSelected
import BtcLean.Impl.ISA.RV64.VerifyZeroDecision
import BtcLean.Impl.ISA.RV64.VerifyZeroCheckSig
import BtcLean.Impl.ISA.RV64.VerifyNullOutcome
import BtcLean.Impl.ISA.Spend.KeyHashZeroSignature

/-!
  # The public RV64 return for a zero-length P2PKH signature

  The caller selects the transaction input and coin before loading the
  original signature script. Every encoding of a zero-length signature
  leads to the same two rejection paths. The key hash determines which
  instruction reports the error.

  Checked claims:
  * Every permitted digest and comparison reply leads to the Script verdict.
  * A concrete checked return restores the caller and clears the result register.
  * The error word is 2 after CHECKSIG and 11 after a key hash mismatch.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Script (Flags)
open Verify
open VerifyWitness (sp away)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {op : UInt8} {key : Script.Token} {hash : List UInt8} {block : BtcLean.Block}

/-- The selected zero-length signature rejects for every permitted
digest and comparison reply. Both branches return the Script verdict. -/
theorem zeroRejects_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.ZeroSignaturePush input.scriptSig.code.val op key)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Script.scriptCheck flags coins i tx = false ∧
      if Hash160.hash160 key.data = hash then
        NullRejectsSignature flags tx i input coin hash key (Script.scriptCheck flags coins i tx)
      else
        NullRejectsCommitment flags tx i input coin hash key
          (Script.scriptCheck flags coins i tx) := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have reject := Spend.scriptCheck_keyHashZeroSignature flags ordered selected spent seq lock size
  have limits := Spend.TxLimits.of_weight weight member
  obtain ⟨loaded, array, fresh, s, t, entry, view, prior⟩ :=
    zeroHashSelected flags limits selected seq lock size
  have decision := entry.decisionOfBounds seq.bounds size
  obtain ⟨pos, bound⟩ := seq.bounds
  refine ⟨reject, ?_⟩
  split
  · rename_i matched
    refine ⟨loaded, array, fresh, s, t, entry, ?_⟩
    unfold NullCheckSigThrough
    apply NullDecisionThroughAt.extend (before := fun _ _ _ _ => True) decision
    intro out w u v done pub pair branch _
    obtain ⟨y, pass⟩ := entry.passOfBound bound size matched done pub pair branch
    obtain ⟨z, trace, start⟩ := pass.enter size
    have active := start.2.2.2.2.2
    obtain ⟨_, _, _, caller, _⟩ := active.caller
    have frame : LockKept w.mem z.mem := caller.2
    have saved := entry.returnStateOfBound (v := z) bound pub frame
    obtain ⟨_, _, _, _, _, _, _, _, word, _⟩ := active.control
    obtain ⟨witness, read, index⟩ := pub.selected entry done frame limits selected view prior
    obtain ⟨back, helper⟩ := entry.resultOfBounds seq.bounds size pub start witness
    have arr := (entry.layoutOfBound bound).1
    subst array
    obtain ⟨_, depth⟩ := helper.depth size pos bound
    obtain ⟨after, leave⟩ := depth.exit bound size
    obtain ⟨result, returned⟩ := leave.finishFalse size bound
    refine ⟨y, z, pass, trace, start, start.1, saved, word.trans (masks flags).1,
      saved.bit.trans (masks flags).2.2.2.2.1, saved.copy, witness, read, index, back, after,
      result, helper, leave, returned, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, no, _⟩ := returned
    rw [no, reject]
    rfl
  rename_i different
  refine ⟨loaded, array, fresh, s, t, entry, ?_⟩
  apply decision.extend
  intro out w u v done pub pair branch _
  obtain ⟨_, _, frame, _⟩ := decisionCallerNull pair branch
  have control : readLE v.mem (child sp + 56) 8 = readLE u.mem (child sp + 56) 8 := by
    apply branch.read <;> exact away (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, word, _⟩ := pair.2.2.2.2.2.control
  obtain ⟨witness, read, index⟩ := pub.selected entry done frame limits selected view prior
  obtain ⟨back, fail⟩ := entry.mismatchOfBound bound pub pair branch size different
  obtain ⟨result, path⟩ := fail.finish branch pair (entry.history size done) bound size different
  refine ⟨control.trans (word.trans (masks flags).1),
    frame.bit.trans (pub.bit.trans (masks flags).2.2.2.2.1), frame.savedNull pub.saved bound,
    witness, read, index, back, result, fail, path, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, no, _⟩ := path
  rw [no, reject]
  rfl

/-- The selected caller reaches the final RET with a false verdict and
the original registers restored. A matching key yields error 2, while
a mismatched key yields error 11. -/
theorem existsZeroReturn_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.ZeroSignaturePush input.scriptSig.code.val op key)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ∃ result, NullOutcome flags tx i input coin hash key result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 =
        (if Hash160.hash160 key.data = hash then 2 else 11 : BitVec 32) := by
  obtain ⟨reject, all⟩ :=
    zeroRejects_of_weight flags weight member ordered selected spent seq lock size
  rw [reject] at all
  by_cases matched : Hash160.hash160 key.data = hash
  · rw [ite_eq_left matched] at all
    obtain ⟨result, run, registers, frame, no, status⟩ := all.witness
    refine ⟨result, ?_, registers, frame, no, ?_⟩
    · rw [NullOutcome, ite_eq_left matched]
      exact ⟨all, run⟩
    rw [ite_eq_left matched]
    exact status
  rw [ite_eq_right matched] at all
  obtain ⟨result, run, registers, frame, no, status⟩ := all.witness
  refine ⟨result, ?_, registers, frame, no, ?_⟩
  · rw [NullOutcome, ite_eq_right matched]
    exact ⟨all, run⟩
  rw [ite_eq_right matched]
  exact status

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
