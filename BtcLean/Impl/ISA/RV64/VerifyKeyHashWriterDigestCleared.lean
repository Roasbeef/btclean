import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterDigestClear

/-!
  # The digest destination before RV64 Finalize

  The checked call through the resolved stub uses the same
  service that clears memory in the interpreter. The result
  buffer occupies a different region from the SHA receiver.

  Checked claims:
  * Only the result is changed by the zero fill.
  * All message bytes and both saved pointers survive it.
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
variable {bytes script : List UInt8} {ret : Word} {entry : State} {body : TxBody}
open BtcLean.Sha256
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (respond)
open VerifyWitness (fill)


/-- The signing routine and the PLT stub reach the concrete fill
service with a checked request and resume from its exact reply. -/
def ClearPath (s t : State) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧ ClearRequest call ∧ respond call = some t

variable [supplied : Core.CallerMemory (BitVec 64)]

omit supplied in
/-- Any measured fill request from this caller clears its result
without changing a byte of its running message. -/
theorem OutputLive.clearResultAt (live : Core.Sha.Buffered s.mem context bytes)
    (reach : CheckedArrives permissions s fun t =>
      ClearRequest t ∧ DigestFrame entry t ∧ t.mem = s.mem) :
    ∃ t, ClearPath s t ∧ t.pc = coreRV64SignatureHashBase + 758 ∧ DigestFrame entry t ∧
      Core.Sha.Buffered t.mem context bytes := by
  obtain ⟨call, run, request, frame, mem⟩ := reach
  let t : State := ⟨coreRV64SignatureHashBase + 758, call.regs, storeLE 32 call.mem hashResult 0⟩
  have copied : Framed call.mem t.mem hashResult 32 :=
    fun _ _ gap => gap.read_store _ _
  have after : DigestChanges call.mem t.mem := fun a n _ _ high => copied a n high
  have stream : Core.Sha.Buffered call.mem context bytes := by rw [mem]; exact live
  exact ⟨t, ⟨call, run, request, request.cleared⟩, rfl, frame.advance (fun _ _ => rfl) after,
    stream.after copied (away (by decide))⟩

/-- Clearing the result leaves the complete signing message intact
and reaches the setup of the first Finalize call. -/
theorem OutputLive.clearResult (h : OutputLive entry body bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64SignatureHashBase + 740) (dest : entry.regs 10 = hashResult) :
    ∃ t, ClearPath s t ∧ t.pc = coreRV64SignatureHashBase + 758 ∧ DigestFrame entry t ∧
      Core.Sha.Buffered t.mem context bytes :=
  OutputLive.clearResultAt h.stream (h.fillCall image size pc dest)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
