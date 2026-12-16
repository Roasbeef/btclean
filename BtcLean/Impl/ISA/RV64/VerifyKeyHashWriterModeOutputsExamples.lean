import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputsWitness
import BtcLean.Impl.ISA.Spend.LegacyHashPresent

/-!
  # RV64 reaches the lock time after zero or three outputs

  Both weighted transactions select input two. NONE writes only
  the zero count. SINGLE writes two blanks before the real row,
  leaving the fourth row out of the message.

  Checked claims:
  * NONE reaches the lock time after 154 bytes.
  * In-range SINGLE reaches the same load after 182 bytes.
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

/-- The NONE path reaches the real lock-time load after its zero count. -/
theorem noneOutputs :
    let f := noOutputs
    ∃ entry t : State,
      SelectedHash f.tx 2 f.coin f.hash f.signature.data 2 entry ∧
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
  obtain ⟨entry, t, origin, _, pc, count, live⟩ :=
    existsOutputs_of_weight weight member ordered f.selected (by rfl) f.seq f.pk f.size f.same
      f.good last regular
  have length : (Script.Sighash.legacyPreimage (Spend.keyHashCode f.hash f.signature.data)
      f.tx.body 2 (2 : UInt8).toUInt32).length = 162 := noOutputs_message.2.1
  rw [length] at count live
  exact ⟨entry, t, origin, pc, count, live⟩

/-- In-range SINGLE reaches the lock-time load after two blank rows and one real row. -/
theorem presentOutputs :
    let f := presentSource
    ∃ entry t : State,
      SelectedHash present 2 f.coin f.hash f.signature.data 3 entry ∧
      t.pc = coreRV64SignatureHashBase + 710 ∧ readLE t.mem (context + 96) 8 = 182 ∧
      Core.Sha.Buffered t.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode f.hash f.signature.data)
          present.body 2 3).take 182) := by
  intro f
  obtain ⟨⟨b, weight, member⟩, selected, sig, rows, outs, _⟩ := present_fields
  let coins := [f.coin, f.coin, f.coin]
  have ordered : coins.length = present.body.inputs.val.length := rows.symm
  have last : f.signature.data.getLast? = some 3 := by
    rw [show f.signature.data = [3] from sig]
    rfl
  have regular : ¬(isSingle (3 : UInt8).toUInt32 ∧ present.body.outputs.val.length ≤ 2) :=
    fun h => (by omega : ¬present.body.outputs.val.length ≤ 2) h.2
  obtain ⟨entry, t, origin, _, pc, count, live⟩ :=
    existsOutputs_of_weight weight member ordered selected (by rfl) f.seq f.pk f.size f.same
      f.good last regular
  have length : (Script.Sighash.legacyPreimage (Spend.keyHashCode f.hash f.signature.data)
      present.body 2 (3 : UInt8).toUInt32).length = 190 := present_message.1
  rw [length] at count live
  exact ⟨entry, t, origin, pc, count, live⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
