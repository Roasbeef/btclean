import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactRequest
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactFirst
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactPayload

/-!
  # The two possible RV64 CompactSize service calls

  Start from the linked encoder, recover its guard cell and run
  to the first call. The payload comes from the saved count after
  any reply to the marker.

  Checked claims:
  * The first request follows the caller's width decision.
  * Every permitted marker response leads to the correct payload request.
  * Both requests preserve the caller slots and exact stream prefix.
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

variable {nested : Bool}
variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {script bytes : List UInt8} {ret : Word} {n : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The loaded helper reaches the first exact request and retains
both the count and the receiver needed by a larger encoding. -/
theorem CompactEntry.first (h : CompactEntry bytes n ret s nested)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000) :
    ∃ t, CheckedTrace permissions s t ∧ CompactLive nested s bytes t ∧
      Request bytes (firstChunk n) (firstLink n) t ∧ t.regs 8 = word n ∧
      (253 ≤ n → t.regs 9 = context) := by
  obtain ⟨mapped, ex⟩ := compactText image size
  obtain ⟨a, path, pc, top, count, ctx, arg, ptr, held, mem⟩ :=
    compactStart mapped ex h.top h.args.1 h.args.2 h.width
      (image.field size rfl (by decide)) h.guard
  rw [← h.pc] at path
  have init := h.live top ptr held mem
  obtain ⟨t, run, target, link, stack, still, next, rcvr, src, len, guard, keep, written⟩ :=
    compactFirst (path.mapped mapped ex.2) ex top count ctx arg ptr h.width
  rw [← pc] at run
  have live : CompactLive nested s bytes t :=
    init.store stack guard keep (by rw [written]; exact firstSlot_frame _ _)
  refine ⟨t, path.trans run, live,
    live.request image size target link (firstLink_access ex n) rcvr src ?_ ?_
      (first_slice n) ?_, still, next⟩
  · rw [len, first_length]
    rfl
  · rw [first_length]
    have := h.fits
    omega
  rw [written, len]
  exact first_argument _ _

/-- After any permitted reply to the marker the helper uses the
saved count to submit its low two or four bytes from the next slot. -/
theorem CompactEntry.payload (h : CompactEntry bytes n ret s nested)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (live : CompactLive nested s bytes t) (marker : Request bytes (firstChunk n) (firstLink n) t)
    (count : t.regs 8 = word n) (receiver : t.regs 9 = context)
    (large : 253 ≤ n) (reply : Reply t u) :
    ∃ v, CheckedTrace permissions u v ∧ CompactLive nested s (bytes ++ firstChunk n) v ∧
      Request (bytes ++ firstChunk n) (payloadChunk n) (payloadLink n) v := by
  obtain ⟨pc, kept, now⟩ := live.returned marker reply
  obtain ⟨mapped, ex⟩ := compactText (now.changes.parent.writes.image image) size
  obtain ⟨v, path, target, link, top, ctx, src, len, ptr, held, mem⟩ :=
    compactPayload mapped ex now.top ((kept 8 (by decide)).trans count)
      ((kept 9 (by decide)).trans receiver) now.guard large
  rw [← pc] at path
  have after : CompactLive nested s (bytes ++ firstChunk n) v :=
    now.store top ptr held (by rw [mem]; exact payloadSlot_frame _ _)
  refine ⟨v, path, after,
    after.request image size target link (payloadLink_access ex n) ctx src ?_ ?_
      (payload_slice n) ?_⟩
  · rw [len, payloadChunk, CompactSize.encodeFixedWidth_length, payloadSize]
    split <;> rfl
  · rw [List.length_append, first_length, payloadChunk, CompactSize.encodeFixedWidth_length,
      payloadSize]
    have := h.fits
    split <;> omega
  rw [mem, len]
  exact payload_argument _ _

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
