import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeCases

/-!
  # Three measured preimages at RV64 digest setup

  The three cases use their own transactions and coin lists.
  The receiver count differs at the same checked digest site.

  Checked claims:
  * Each selected case reaches the independent signing bytes.
  * Receiver counts are 90, 162 and 190 for the three respective methods.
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

open BtcLean.Sha256

/-- The real caller reaches its complete preimage and measured count. -/
def ExampleMessage (tx : Tx) (f : Fixture) (method : UInt8) (length : Nat) : Prop :=
  ∃ entry t : State, SelectedHash tx 2 f.coin f.hash f.signature.data method entry ∧
    localTest entry = Script.scriptCheck .none [f.coin, f.coin, f.coin] 2 tx ∧
    t.pc = coreRV64SignatureHashBase + 740 ∧ readLE t.mem (context + 96) 8 = word length ∧
    Core.Sha.Buffered t.mem context
      (message tx.body 2 (Spend.keyHashCode f.hash f.signature.data) method) ∧
    sha256 (stateBytes (Core.Sha.finish t.mem context)) =
      (Script.Sighash.legacy (Spend.keyHashCode f.hash f.signature.data) tx 2 method.toUInt32).bytes

/-- The selected fixture supplies all operands for a complete writer response path. -/
theorem Case.atMessage (c : Case tx f method length) : ExampleMessage tx f method length := by
  obtain ⟨b, weight, member⟩ := c.weighted
  let coins := [f.coin, f.coin, f.coin]
  have ordered : coins.length = tx.body.inputs.val.length := c.rows.symm
  obtain ⟨entry, t, origin, test, pc, count, live, result⟩ :=
    existsMessage_of_weight weight member ordered c.selected (by rfl) f.seq f.pk f.size f.same
      f.good c.last c.regular
  refine ⟨entry, t, origin, test, pc, ?_, live, result⟩
  rw [← c.bytes]
  exact count

/-- Isolating one input, dropping all outputs and selecting output
two reach the same code with their own complete messages. -/
theorem messageExamples :
    ExampleMessage bulk.tx bulk 0x81 90 ∧ ExampleMessage noOutputs.tx noOutputs 2 162 ∧
      ExampleMessage present presentSource 3 190 :=
  ⟨isolatedCase.atMessage, noneCase.atMessage, presentCase.atMessage⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
