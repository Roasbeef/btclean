import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputCount
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeInputsWitness

/-!
  # The RV64 output stream and live caller

  The NONE path returns directly to the lock time and needs no
  output-loop register. Each path retains the selected index, mode
  and original method word while accumulating its result.

  Checked claims:
  * The initial prefix appends exactly the effective count.
  * A framed update preserves the live fields and their origin.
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
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin} {size : hash.length = 20}

/-- The measured output prefix follows the same selected inputs
as the independent signing body. -/
def outputs (body : TxBody) (i j : Nat) (method : UInt8) (hash signature : List UInt8)
    (size : hash.length = 20) : List UInt8 :=
  SerializerOutputs.bytes (LegacySigning.modified body i
    (LegacyInputs.keyHashScript hash signature size) method.toUInt32) j

/-- The first output prefix adds the effective output count to
the completed effective inputs. -/
theorem outputs_start (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (size : hash.length = 20) :
    outputs body i 0 method hash signature size =
      records body i (inputCount body method.toUInt32) method hash signature size ++
        CompactSize.encode (UInt64.ofNat (outputCount body i method.toUInt32)) :=
  Core.Legacy.output_start valid regular (LegacyInputs.keyHashScript hash signature size)

/-- The signing call, output selector and SHA receiver stay live through the loop. -/
structure Sending (entry : State) (body : TxBody) (i : Nat) (method : UInt8)
    (bytes : List UInt8) (s : State) : Prop where
  /-- The signing frame and caller environment remain in place. -/
  base : s.regs 2 = hashFrame ∧ s.regs 3 = entry.regs 3 ∧ s.regs 4 = entry.regs 4
  /-- Unless the loop is bypassed the count is the effective count. -/
  count : ¬isNone method.toUInt32 → s.regs 18 = word (outputCount body i method.toUInt32)
  /-- The same receiver, transaction and selected index supply the fields. -/
  args : s.regs 20 = context ∧ s.regs 21 = transaction ∧ s.regs 27 = word i
  /-- The output selector reads the original base mode. -/
  mode : readLE s.mem (hashFrame + 8) 8 = word method.toNat &&& 31
  /-- The prologue's result, method and register saves remain available. -/
  saved : HashSaved entry.regs s.mem
  /-- The transaction, loaded code and external caller are preserved. -/
  writes : PubWrites entry.mem s.mem
  /-- The measured receiver represents the complete running prefix. -/
  stream : Core.Sha.Buffered s.mem context bytes

/-- A local stack update or returned SHA call with preserved
registers carries the same caller and the new stream. -/
theorem Sending.advance {more : List UInt8} (h : Sending entry body i method bytes s)
    (kept : ParserKept s.regs t.regs) (changed : InputChanges s.mem t.mem)
    (stream : Core.Sha.Buffered t.mem context more) :
    Sending entry body i method more t := by
  unfold ParserKept at kept
  refine ⟨?_, ?_, ?_, ?_, changed.saved h.saved, below_trans h.writes changed.writes, stream⟩
  · simpa (disch := decide) only [kept] using h.base
  · simpa (disch := decide) only [kept] using h.count
  · simpa (disch := decide) only [kept] using h.args
  rw [changed _ _ (away (by decide)) (away (by decide))]
  exact h.mode

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
