import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeCases
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeRejection

/-!
  # Two RV64 regular rejections after signing

  The signatures contain just their method byte. The two
  different output paths execute before the checker returns
  the evaluated false result at the public caller.

  Checked claims:
  * NONE and present SINGLE each restore the original frame and return status two.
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
open BtcLean.Secp256k1
open VerifySequenceFixture (regs)

/-- A reached parser rejection and the independent check agree for this fixture. -/
def ExampleReject (encode : Point → Vector UInt8 64)
    (tx : Tx) (f : Fixture) (method : UInt8) : Prop :=
  Script.scriptCheck .none [f.coin, f.coin, f.coin] 2 tx = false ∧
  Rejects encode tx 2 f.input f.coin f.hash f.signature f.key method false ∧
    ∃ final, Rejection encode tx 2 f.coin f.hash f.signature.data f.key.data method final ∧
      GetOp.Restored regs final.regs ∧ final.pc = 0x6200 ∧ final.regs 10 = 0 ∧
      (readLE final.mem 0x4000 4).truncate 32 = 2

/-- A method without a signature reaches the measured false exit
after the selected signing mode has supplied its full digest. -/
theorem Case.reject (c : Case tx f method length) (encode : Point → Vector UInt8 64)
    (absent : f.signature.data = [method]) : ExampleReject encode tx f method := by
  obtain ⟨_, weight, member⟩ := c.weighted
  let coins := [f.coin, f.coin, f.coin]
  have ordered : coins.length = tx.body.inputs.val.length := c.rows.symm
  obtain ⟨verdict, run⟩ := reject_of_weight encode weight member ordered c.selected (by rfl)
    f.seq f.pk f.size f.same f.good c.last c.regular (.inr (by rw [absent]; rfl))
  rw [verdict] at run
  obtain ⟨final, back⟩ := run.witness f.good
  exact ⟨verdict, run, final, back, back.restored, back.result⟩

/-- The same observed rejection follows both the zero-output path and
the two blanks followed by the selected third output. -/
theorem rejectExamples (encode : Point → Vector UInt8 64) :
    ExampleReject encode noOutputs.tx noOutputs 2 ∧ ExampleReject encode present presentSource 3 :=
  ⟨noneCase.reject encode noOutputs_fields.2.1, presentCase.reject encode present_fields.2.2.1⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
