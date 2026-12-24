import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeMessageWitness
import BtcLean.Impl.ISA.Spend.LegacyHashPresent

/-!
  # Three weighted RV64 signing cases

  Each fixture has three inputs and selects input two. Only the
  present-output SINGLE fixture uses a replacement output vector.

  Checked claims:
  * NONE and present SINGLE have 162 and 190 signing bytes.
  * The ANYONECANPAY example has 90 signing bytes.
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
open Core.Legacy (outputCount)
variable {tx : Tx} {f : Fixture} {length : Nat}

open private sampleAll from BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-- A fixture selects input two and has this method and preimage length. -/
structure Case (tx : Tx) (f : Fixture) (method : UInt8) (length : Nat) : Prop where
  /-- The transaction belongs to a block within the weight bound. -/
  weighted : ∃ b : BtcLean.Block, b.WeightWithinLimit ∧ tx ∈ b.txs.val
  /-- Input two supplies the same unlocking program. -/
  selected : tx.body.inputs.val[2]? = some f.input
  /-- There are two earlier inputs. -/
  rows : tx.body.inputs.val.length = 3
  /-- The method is the final byte of the first push. -/
  last : f.signature.data.getLast? = some method
  /-- SINGLE has a corresponding output. -/
  regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ 2)
  /-- The independent preimage has the stated length. -/
  bytes : (message tx.body 2 (Spend.keyHashCode f.hash f.signature.data) method).length = length

/-- The NONE example omits its only output. -/
theorem noneCase : Case noOutputs.tx noOutputs 2 162 := by
  obtain ⟨weight, sig, rows, _, _⟩ := noOutputs_fields
  exact ⟨weight, noOutputs.selected, rows, by rw [sig]; rfl,
    fun h => (by decide : ¬isSingle (2 : UInt8).toUInt32) h.1, noOutputs_message.2.1⟩

/-- The SINGLE example includes the third of four outputs. -/
theorem presentCase : Case present presentSource 3 190 := by
  obtain ⟨weight, selected, sig, rows, outs, _⟩ := present_fields
  exact ⟨weight, selected, rows, by rw [sig]; rfl,
    fun h => (by omega : ¬present.body.outputs.val.length ≤ 2) h.2, present_message.1⟩

/-- The isolated example writes just input two followed by one output and the full tag. -/
theorem isolatedCase : Case bulk.tx bulk 0x81 90 := by
  have valid := (List.getElem?_eq_some_iff.mp bulk.selected).choose
  have regular : ¬(isSingle (0x81 : UInt8).toUInt32 ∧ bulk.tx.body.outputs.val.length ≤ 2) :=
    fun h => bulk_fields.2.2.2.2 h.1
  refine ⟨⟨sampleAll bulk, by decide +kernel, .head _⟩, bulk.selected, rfl,
    bulk_fields.2.1, regular, ?_⟩
  have ne : bulk.signature.data ≠ bulk.hash := fun eq => by
    have n := bulk_fields.1
    rw [eq, bulk.size] at n
    contradiction
  have before := Core.Legacy.record_length (method := (0x81 : UInt8).toUInt32)
    (sig := bulk.signature.data) valid bulk.size le_rfl
  dsimp only at before
  rw [ite_eq_left (Core.Legacy.selectedInput_valid valid _),
    Spend.keyHashCode_length bulk.size, ite_eq_right ne] at before
  have done := Core.Legacy.output_complete (sig := bulk.signature.data) valid regular bulk.size
  dsimp only at done
  have active : 0 < outputCount bulk.tx.body 2 (0x81 : UInt8).toUInt32 := by decide
  have step := Core.Legacy.output_step regular
    (Spend.LegacyInputs.keyHashScript bulk.hash bulk.signature.data bulk.size) active
  dsimp only at step
  rw [Core.Legacy.output_original (method := (0x81 : UInt8).toUInt32) _
    (fun h => bulk_fields.2.2.2.2 h.1)] at step
  rw [message, ← done, show outputCount bulk.tx.body 2 (0x81 : UInt8).toUInt32 = 0 + 1 from rfl,
    step, Core.Legacy.output_start valid regular]
  simp only [List.length_append, before]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
