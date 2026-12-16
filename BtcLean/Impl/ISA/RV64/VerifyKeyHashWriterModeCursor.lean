import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeSlots

/-!
  # A common input cursor for RV64 signing methods

  The effective position and the signed index can differ. The
  retained original index selects the script while the position
  counts records already submitted to SHA.

  Checked claims:
  * A framed write carries the mode-specific state to the next call.
  * The first cursor follows the checked setup with a measured count.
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

/-- The effective input prefix after exactly j records. -/
def records (body : TxBody) (i j : Nat) (method : UInt8) (hash signature : List UInt8)
    (size : hash.length = 20) : List UInt8 :=
  Spend.SerializerInputs.bytes
    (Spend.LegacySigning.modified body i (Spend.LegacyInputs.keyHashScript hash signature size)
      method.toUInt32) j

/-- The live source, effective position and selected script stay tied
to the same hash caller and buffered prefix. -/
structure Cursor (entry : State) (body : TxBody) (i j : Nat) (method : UInt8)
    (bytes : List UInt8) (s : State) : Prop where
  /-- The position and selected index come from distinct registers. -/
  regs : InputRegs entry.regs i j s.regs
  /-- The original caller's link and registers are saved. -/
  saved : HashSaved entry.regs s.mem
  /-- The saved effective count and both masks are still readable. -/
  slots : Slots body method s.mem
  /-- Only the active caller region may have changed. -/
  writes : PubWrites entry.mem s.mem
  /-- The receiver represents this exact byte prefix. -/
  stream : Core.Sha.Buffered s.mem context bytes

/-- Every framed SHA response preserves the effective position and
the original method alongside the updated prefix. -/
theorem Cursor.advance {more : List UInt8} (h : Cursor entry body i j method bytes s)
    (held : ParserKept s.regs t.regs) (changed : InputChanges s.mem t.mem)
    (stream : Core.Sha.Buffered t.mem context more) : Cursor entry body i j method more t := by
  refine ⟨?_, changed.saved h.saved, h.slots.after changed,
    below_trans h.writes changed.writes, stream⟩
  unfold ParserKept at held
  simpa (disch := decide) only [InputRegs, held] using h.regs

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The first test sees the measured header prefix and the
selected byte offset, including on the one-input path. -/
theorem firstCursor (h : AtInputs body i method entry s)
    (image : ImageAt hash entry.mem) (size : hash.length = 20)
    (valid : i < body.inputs.val.length) (signature : List UInt8) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = coreRV64SignatureHashBase + 312 ∧
      Cursor entry body i 0 method (records body i 0 method hash signature size) t ∧
      readLE t.mem (hashFrame + 72) 8 = word (104 * i) := by
  obtain ⟨mapped, ex⟩ := (h.live.writes.image image).signatureHash size
  obtain ⟨t, path, pc, regs, mem⟩ := beginLoop mapped ex h.live.top h.live.platform.1
    h.live.platform.2 h.live.sources.1 h.live.index.1 h.live.receiver h.live.sources.2
    h.live.index.2 h.live.modes.1
  rw [← h.pc] at path
  have frame : Framed s.mem t.mem (hashFrame + 32) 48 := by
    rw [mem]
    exact setup_frame _ _
  have slots := setup_slots h
  rw [← mem] at slots
  refine ⟨t, path, pc, ⟨regs, ?_, slots.1, below_trans h.live.writes ?_, ?_⟩, slots.2⟩
  · rw [mem]
    exact setup_saved h.live.saved _
  · exact fun a n gap => frame a n (gap.storeField 368 48 (by decide))
  rw [records, ← Core.Legacy.inputPrefix_eq valid]
  exact h.live.stream.after frame (away (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
