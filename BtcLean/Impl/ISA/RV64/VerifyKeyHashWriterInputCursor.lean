import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputFrame
import BtcLean.Impl.ISA.Core.LegacyRecordPoint
import BtcLean.Impl.ISA.Core.LegacyOutpoint

/-!
  # RV64 SIGHASH_ALL just before each input

  At loop entry the cursor describes the number of records already
  written. The selected input index remains in a separate register
  and the body is the original transaction in caller memory.

  Checked claims:
  * The first cursor has both counters at zero and the correct prefix.
  * A framed helper preserves the cursor while advancing the stream.
  * All prefixes before the next record have room for another input.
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

open Core.Legacy (inputPrefix)
open BtcLean.Serialize

open Spend

/-- Serialize the version, input count and first j inputs after
applying the actual P2PKH signing script at the selected index. -/
def inputBytes (body : TxBody) (i j : Nat) (hash signature : List UInt8)
    (size : hash.length = 20) : List UInt8 :=
  SerializerInputs.bytes (LegacySigning.modified body i
    (LegacyInputs.keyHashScript hash signature size) 1) j

/-- The four MiB prefix bound leaves space in the receiver's counter
for the largest P2PKH input record. -/
theorem inputBytes_fit (limits : Spend.TxLimits body) (size : hash.length = 20) :
    (inputBytes body i j hash signature size).length + 66 < 2 ^ 64 := by
  have bound : (inputBytes body i j hash signature size).length ≤ 2 ^ 22 :=
    SerializerInputs.bound limits size j
  omega

/-- At each write, this same cursor connects the original hash
caller with the current loop registers, live slots and SHA state. -/
structure InputCursor (entry : State) (body : TxBody) (i j : Nat)
    (bytes : List UInt8) (s : State) : Prop where
  /-- The loop position and original input index are both live. -/
  regs : InputRegs entry.regs i j s.regs
  /-- The original caller survives every record. -/
  saved : HashSaved entry.regs s.mem
  /-- The count, version flags and two temporary pointers remain available. -/
  slots : InputFields body s.mem
  /-- The caller's script and transaction memory cannot have changed. -/
  writes : PubWrites entry.mem s.mem
  /-- The SHA state represents precisely this prefix. -/
  stream : Core.Sha.Buffered s.mem context bytes

/-- The same loop counters and frame hold after a callee that
preserves the ABI and returns the given SHA state. -/
theorem InputCursor.advance {more : List UInt8} (h : InputCursor entry body i j bytes s)
    (held : ParserKept s.regs t.regs) (changed : InputChanges s.mem t.mem)
    (stream : Core.Sha.Buffered t.mem context more) : InputCursor entry body i j more t := by
  refine ⟨?_, changed.saved h.saved, changed.fields h.slots,
    below_trans h.writes changed.writes, stream⟩
  unfold ParserKept at held
  simpa (disch := decide) only [InputRegs, held] using h.regs

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At the first loop test the measured stream is exactly the
zero-record prefix of the independently modified body. -/
theorem AtInputs.beginAll (h : AtInputs body i 1 entry s)
    (image : ImageAt hash entry.mem) (size : hash.length = 20)
    (valid : i < body.inputs.val.length) (signature : List UInt8) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = coreRV64SignatureHashBase + 312 ∧
      InputCursor entry body i 0 (inputBytes body i 0 hash signature size) t := by
  obtain ⟨mapped, ex⟩ := (h.live.writes.image image).signatureHash size
  have mode : readLE s.mem (hashFrame + 8) 8 = 1 := h.live.modes.1
  obtain ⟨t, path, pc, regs, mem⟩ := inputStart mapped ex h.live.top h.live.platform.1
    h.live.platform.2 h.live.sources.1 h.live.index.1 h.live.receiver h.live.sources.2
    h.live.index.2 mode
  rw [← h.pc] at path
  have frame : Framed s.mem t.mem (hashFrame + 32) 48 := by
    rw [mem]
    exact inputSetup_frame _ _
  refine ⟨t, path, pc, regs, ?_, ?_, below_trans h.live.writes ?_, ?_⟩
  · rw [mem]
    exact inputSetup_saved h.live.saved _
  · rw [mem]
    exact inputSetup_fields mode h.live.modes.2 h.count _
  · exact fun a n gap => frame a n (gap.storeField 368 48 (by decide))
  rw [inputBytes, ← Core.Legacy.inputPrefix_eq valid]
  exact h.live.stream.after frame (away (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
