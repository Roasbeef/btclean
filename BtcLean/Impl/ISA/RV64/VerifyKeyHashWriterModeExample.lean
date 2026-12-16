import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeReach
import BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-!
  # The RV64 ANYONECANPAY outpoint at a nonzero position

  The 520-byte fixture selects the third input with method 0x81.
  This claim ends at the first script load, before any key or
  signature verification.

  Checked claims:
  * At +358 the effective position is zero while the saved offset
    is 208 bytes and the original index is two.
  * The receiver has exactly the first 41 bytes of the signing message.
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

/-- Method 0x81 submits input two as position zero and retains
that same offset across both measured SHA calls. -/
theorem isolatedPoint :
    ∃ entry t : State, SelectedHash bulk.tx 2 bulk.coin bulk.hash bulk.signature.data 0x81 entry ∧
      t.pc = coreRV64SignatureHashBase + 358 ∧ t.regs 22 = 0 ∧ t.regs 27 = 2 ∧
      readLE t.mem hashFrame 8 = 208 ∧ readLE t.mem (context + 96) 8 = 41 ∧
      Core.Sha.Buffered t.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode bulk.hash bulk.signature.data)
          bulk.tx.body 2 0x81).take 41) := by
  have weight : (sampleAll bulk).WeightWithinLimit := by decide +kernel
  have member : bulk.tx ∈ (sampleAll bulk).txs.val := .head _
  let coins := [bulk.coin, bulk.coin, bulk.coin]
  have ordered : coins.length = bulk.tx.body.inputs.val.length := rfl
  obtain ⟨entry, _, _, _, _, origin, _, _, _, _, _, _, _, _, _, pair⟩ :=
    (reachPoint_of_weight weight member ordered bulk.selected (by rfl) bulk.seq bulk.pk bulk.size
      bulk.same bulk.good bulk_fields.2.1 (fun h => bulk_fields.2.2.2.2 h.1)).witness
  obtain ⟨t, pc, offset, live, preimage⟩ := pair.witness
  obtain ⟨_, _, _, _, _, _, _, _, _, walk, _, chosen⟩ := live.regs
  refine ⟨entry, t, origin, pc, walk, chosen, offset (by decide), ?_, preimage⟩
  have count := live.stream.count
  rw [pointBytes_length, records, ← Core.Legacy.inputPrefix_eq
    (List.getElem?_eq_some_iff.mp bulk.selected).choose] at count
  exact count

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
