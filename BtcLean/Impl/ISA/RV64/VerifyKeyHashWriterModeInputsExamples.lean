import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeInputsWitness
import BtcLean.Impl.ISA.Spend.LegacyHashNone

/-!
  # The measured RV64 input prefix for SIGHASH_NONE

  Before the output test, the original two earlier sequences
  have been replaced and the third retained. The loop has advanced
  over all three input records.

  Checked claims:
  * The running offset reaches 312 while the selected index remains two.
  * The receiver contains the first 153 bytes of the independent message.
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

/-- Method two reaches the actual output test with 153 measured
bytes covering the three modified inputs. -/
theorem noneInputs :
    let f := noOutputs
    ∃ entry t : State, SelectedHash f.tx 2 f.coin f.hash f.signature.data 2 entry ∧
      t.pc = coreRV64SignatureHashBase + 690 ∧ t.regs 22 = 3 ∧
      t.regs 24 = 312 ∧ t.regs 27 = 2 ∧ readLE t.mem (context + 96) 8 = 153 ∧
      Core.Sha.Buffered t.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode f.hash f.signature.data)
          f.tx.body 2 2).take 153) := by
  intro f
  obtain ⟨⟨b, weight, member⟩, sig, rows, _, _⟩ := noOutputs_fields
  let coins := [f.coin, f.coin, f.coin]
  have ordered : coins.length = f.tx.body.inputs.val.length := rows.symm
  have last : f.signature.data.getLast? = some 2 := by
    rw [show f.signature.data = [2] from sig]
    rfl
  have regular : ¬(isSingle (2 : UInt8).toUInt32 ∧ f.tx.body.outputs.val.length ≤ 2) :=
    fun h => (by decide : ¬isSingle (2 : UInt8).toUInt32) h.1
  obtain ⟨entry, t, origin, _, pc, walk, offset, chosen, count, live⟩ :=
    existsInputs_of_weight weight member ordered f.selected (by rfl) f.seq f.pk f.size f.same
      f.good last regular
  have ne : f.signature.data ≠ f.hash := fun eq => by
    have n := congrArg List.length eq
    rw [show f.signature.data = [2] from sig, f.size] at n
    contradiction
  rw [Spend.keyHashCode_length f.size, ite_eq_right ne] at count live
  exact ⟨entry, t, origin, pc, walk, offset, chosen, count, live⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
