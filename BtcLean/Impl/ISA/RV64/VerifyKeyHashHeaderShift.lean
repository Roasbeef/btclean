import BtcLean.Impl.ISA.RV64.VerifyKeyHashHeaderMove

/-!
  # Resuming the RV64 two-byte header write

  The two-byte shift passes an empty range at the end of the script.
  The stub and copy response are the same as in the marker insertion.

  Checked claims:
  * The reached copy returns with both length registers and the marker intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig script hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable [supplied : Core.CallerMemory (BitVec 64)]

variable [room : StackRoom (BitVec 64)]

/-- The zero-count call for a PUSHDATA2 header returns with the
unaltered marker, original length and its two-byte store cursor. -/
theorem AtMarker.shiftTwo (h : AtMarker script signature key ptr address array b z y)
    (size : script.length ≤ 10000) (bound : signature.length ≤ 520)
    (big : ¬ signature.length ≤ 255) :
    ∃ back, ZeroMove (coreRV64BuildSignatureScriptBase + 440) builderFrame
      (pushObject + 1) (pushObject + 3) y back ∧
      back.pc = coreRV64BuildSignatureScriptBase + 440 ∧ back.mem = y.mem ∧
      BuildLive b.regs array back.regs ∧ back.regs 9 = pushObject + 1 ∧
      back.regs 19 = word signature.length ∧ back.regs 20 = word signature.length := by
  have pc := h.pc
  rw [markerLink, byWidth, ite_eq_right (by omega), ite_eq_right big] at pc
  have mapped := h.image.mapped size (imageIndex coreRV64BuildSignatureScriptBase)
    rfl (by decide +kernel)
  obtain ⟨v, trace, entry, link, liveAt, cursor, len, lo, dst, src, zero, mem⟩ :=
    wideMove mapped (executable .buildSignature (by decide +kernel)) h.regs h.count
      (signatureHeader h.store) bound
  rw [← pc] at trace
  obtain ⟨back, service, ra, same, keep⟩ := zeroMove ((h.image.trace trace).move size)
    entry link (by decide) liveAt.1 (by decide) src dst zero (access (by decide))
    (writableAt (by decide))
  refine ⟨back, service.prepend trace, ra, same.trans mem,
    ⟨(keep 2 (by decide)).trans liveAt.1, (keep 8 (by decide)).trans liveAt.2.1,
      (keep 18 (by decide)).trans liveAt.2.2.1, (keep 21 (by decide)).trans liveAt.2.2.2.1, ?_⟩,
    (keep 9 (by decide)).trans cursor, (keep 19 (by decide)).trans len,
    (keep 20 (by decide)).trans lo⟩
  intro j hj
  refine (keep j ?_).trans (liveAt.2.2.2.2 j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
