import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeIsolated
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeExample

/-!
  # The measured RV64 singleton record with a nonzero source index

  This fixture uses the entire selected output script. Its receiver
  contains a five-byte prefix, 41 fixed input bytes and 25 script bytes.

  Checked claims:
  * The effective index advances to one while the selected index stays two.
  * The counted stream has 71 bytes at the output decision.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)

open Spend.LegacyHashExample
open private sampleAll from BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-- The 520-byte example reaches the output branch after the
71-byte input prefix using the original position two. -/
theorem isolatedInput :
    ∃ entry t : State, SelectedHash bulk.tx 2 bulk.coin bulk.hash bulk.signature.data 0x81 entry ∧
      t.pc = coreRV64SignatureHashBase + 690 ∧ t.regs 22 = 1 ∧ t.regs 27 = 2 ∧
      readLE t.mem (context + 96) 8 = 71 ∧
      Core.Sha.Buffered t.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode bulk.hash bulk.signature.data)
          bulk.tx.body 2 0x81).take 71) := by
  have weight : (sampleAll bulk).WeightWithinLimit := by decide +kernel
  have member : bulk.tx ∈ (sampleAll bulk).txs.val := .head _
  let coins := [bulk.coin, bulk.coin, bulk.coin]
  have ordered : coins.length = bulk.tx.body.inputs.val.length := rfl
  obtain ⟨entry, _, _, _, _, origin, _, _, _, _, _, _, _, _, _, path⟩ :=
    (reachIsolated_of_weight weight member ordered bulk.selected (by rfl) bulk.seq bulk.pk bulk.size
      bulk.same bulk.good bulk_fields.2.1 (fun h => bulk_fields.2.2.2.2 h.1) (by decide)).witness
  obtain ⟨t, pc, live, preimage⟩ := path.witness
  obtain ⟨_, _, _, _, _, _, _, _, _, walk, _, chosen⟩ := live.regs
  have valid := (List.getElem?_eq_some_iff.mp bulk.selected).choose
  have count := live.stream.count
  have len :
      (records bulk.tx.body 2 1 0x81
        (Spend.LegacyInputs.keyHashScript bulk.hash bulk.signature.data bulk.size)).length = 71 :=
          by
    rw [records, Core.Legacy.record_length valid bulk.size (by decide)]
    have different : bulk.signature.data ≠ bulk.hash := fun h => by
      have n := bulk_fields.1
      rw [h, bulk.size] at n
      contradiction
    rw [Spend.keyHashCode_length bulk.size, ite_eq_right different]
    rfl
  rw [len] at preimage count
  exact ⟨entry, t, origin, pc, walk, chosen, count, preimage⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
