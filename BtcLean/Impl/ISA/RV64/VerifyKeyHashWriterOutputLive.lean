import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputCount
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputCursor
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactRun

/-!
  # RV64 output prefix and caller state

  Retain the ABI registers, signing frame, transaction and SHA receiver
  across both the count call and the linked output helper. The
  output loop uses two additional registers for its position.

  Checked claims:
  * The count follows all effective inputs in the signing stream.
  * Returning callees with confined writes preserve the caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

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
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open BtcLean.Serialize
open Spend
variable {tx : Tx} {coin : Coin} {input : TxIn}


/-- The first j outputs of the method-one signing transaction
follow the complete input vector and the original output count. -/
def outputBytes (body : TxBody) (i j : Nat) (hash signature : List UInt8)
    (size : hash.length = 20) : List UInt8 :=
  SerializerOutputs.bytes (LegacySigning.modified body i
    (LegacyInputs.keyHashScript hash signature size) 1) j

/-- Writing the original output count establishes the prefix for
zero completed outputs, including when there are no outputs. -/
theorem outputBytes_start (valid : i < body.inputs.val.length) (size : hash.length = 20) :
    outputBytes body i 0 hash signature size =
      inputBytes body i body.inputs.val.length hash signature size ++
        CompactSize.encode (UInt64.ofNat body.outputs.val.length) :=
  Core.Legacy.outputs_start valid (LegacyInputs.keyHashScript hash signature size)

/-- The output vector and receiver have the same caller at every position. -/
structure OutputLive (entry : State) (body : TxBody) (bytes : List UInt8) (s : State) : Prop where
  /-- The outer stack, global and thread pointers still belong to this caller. -/
  base : s.regs 2 = hashFrame ∧ s.regs 3 = entry.regs 3 ∧ s.regs 4 = entry.regs 4
  /-- The count, receiver and transaction come from that caller. -/
  args : s.regs 18 = word body.outputs.val.length ∧ s.regs 20 = context ∧
    s.regs 21 = transaction
  /-- The output selector will keep choosing the original script. -/
  mode : readLE s.mem (hashFrame + 8) 8 = 1
  /-- The hash destination and original registers remain available. -/
  saved : HashSaved entry.regs s.mem
  /-- The checked stores preserve the transaction and executable. -/
  writes : PubWrites entry.mem s.mem
  /-- All bytes so far are represented in the same receiver. -/
  stream : Core.Sha.Buffered s.mem context bytes

/-- Returning from a writer preserves the outer caller and updates
the receiver with exactly the returned byte sequence. -/
theorem OutputLive.advance {more : List UInt8} (h : OutputLive entry body bytes s)
    (kept : ParserKept s.regs t.regs) (changed : Changes s.mem t.mem)
    (stream : Core.Sha.Buffered t.mem context more) : OutputLive entry body more t := by
  unfold ParserKept at kept
  refine ⟨?_, ?_, ?_, changed.saved h.saved, below_trans h.writes changed.writes, stream⟩
  · simpa (disch := decide) only [kept] using h.base
  · simpa (disch := decide) only [kept] using h.args
  rw [changed _ _ (away (by decide)) (away (by decide))]
  exact h.mode

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
