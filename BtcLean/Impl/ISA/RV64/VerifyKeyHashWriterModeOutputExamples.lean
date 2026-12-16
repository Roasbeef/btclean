import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputWitness
import BtcLean.Impl.ISA.Spend.LegacyHashNone

/-!
  # Both RV64 output count return addresses

  The three-input NONE example and the selected-input 0x81 example
  have an original output. Only the second path enters the output loop.

  Checked claims:
  * The zero count returns to the lock time after 154 bytes.
  * The one count returns to the output decision after 72 bytes.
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

/-- The zero count returns to lock time, after all three inputs. -/
theorem noneCount :
    let f := noOutputs
    ∃ entry s t : State, SelectedHash f.tx 2 f.coin f.hash f.signature.data 2 entry ∧
      s.pc = coreRV64SignatureHashBase + 710 ∧ CheckedTrace permissions s t ∧
      t.pc = coreRV64SignatureHashBase + 710 ∧ readLE t.mem (context + 96) 8 = 154 ∧
      Core.Sha.Buffered t.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode f.hash f.signature.data)
          f.tx.body 2 2).take 154) := by
  intro f
  obtain ⟨⟨b, weight, member⟩, sig, rows, _, _⟩ := noOutputs_fields
  let coins := [f.coin, f.coin, f.coin]
  have ordered : coins.length = f.tx.body.inputs.val.length := rows.symm
  have last : f.signature.data.getLast? = some 2 := by
    rw [show f.signature.data = [2] from sig]
    rfl
  have regular : ¬(isSingle (2 : UInt8).toUInt32 ∧ f.tx.body.outputs.val.length ≤ 2) :=
    fun h => (by decide : ¬isSingle (2 : UInt8).toUInt32) h.1
  obtain ⟨entry, s, t, origin, _, link, run, position, _, count, live⟩ :=
    existsOutputCount_of_weight weight member ordered f.selected (by rfl) f.seq f.pk f.size f.same
      f.good last regular
  have ne : f.signature.data ≠ f.hash := fun eq => by
    have n := congrArg List.length eq
    rw [show f.signature.data = [2] from sig, f.size] at n
    contradiction
  rw [Spend.keyHashCode_length f.size, ite_eq_right ne] at count live
  exact ⟨entry, s, t, origin, link, run, position.1, count, live⟩

/-- The count of one returns through the first test with one
output still to write after the isolated input. -/
theorem isolatedCount :
    ∃ entry s t : State,
      SelectedHash bulk.tx 2 bulk.coin bulk.hash bulk.signature.data 0x81 entry ∧
      s.pc = coreRV64SignatureHashBase + 1126 ∧ CheckedTrace permissions s t ∧
      t.pc = coreRV64SignatureHashBase + 1172 ∧ t.regs 18 = 1 ∧
      readLE t.mem (context + 96) 8 = 72 ∧ Core.Sha.Buffered t.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode bulk.hash bulk.signature.data)
          bulk.tx.body 2 0x81).take 72) := by
  have weight : (sampleAll bulk).WeightWithinLimit := by decide +kernel
  have member : bulk.tx ∈ (sampleAll bulk).txs.val := .head _
  let coins := [bulk.coin, bulk.coin, bulk.coin]
  have ordered : coins.length = bulk.tx.body.inputs.val.length := rfl
  obtain ⟨entry, s, t, origin, _, link, run, position, fields, count, live⟩ :=
    existsOutputCount_of_weight weight member ordered bulk.selected (by rfl) bulk.seq bulk.pk
      bulk.size bulk.same bulk.good bulk_fields.2.1 (fun h => bulk_fields.2.2.2.2 h.1)
  have ne : bulk.signature.data ≠ bulk.hash := fun eq => by
    have n := bulk_fields.1
    rw [eq, bulk.size] at n
    contradiction
  rw [Spend.keyHashCode_length bulk.size, ite_eq_right ne] at count live
  exact ⟨entry, s, t, origin, link, run, position.1, fields (by decide), count, live⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
