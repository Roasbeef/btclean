import BtcLean.Impl.ISA.RV64.VerifyKeyHashHeaderWrite

/-!
  # All three RV64 signature header widths

  The two-byte path rejoins the direct one after publishing all three
  bytes. The one-byte length path has its own payload block.

  Checked claims:
  * The long branch reaches the common payload path with the correct length.
  * The complete inline header equals the independent encoding in every branch.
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

variable {heap : Memory}

variable [room : StackRoom (BitVec 64)]

omit room in
/-- An update confined to the destination leaves the saved builder registers intact. -/
theorem BuilderSaved.object (h : BuilderSaved r m) (frame : Framed m heap pushObject 32) :
    BuilderSaved r heap := by
  unfold Framed at frame
  simpa (disch := exact away (by decide)) only [BuilderSaved, frame] using h

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For the largest legal elements the two length bytes are written
after the marker and the linked jump rejoins the direct payload path. -/
theorem AtMarker.large (h : AtMarker script signature key ptr address array b z y)
    (size : script.length ≤ 10000) (bound : signature.length ≤ 520)
    (big : ¬ signature.length ≤ 255) :
    ∃ u, AtHeader script signature array b y u := by
  have form := Spend.signatureHeader_eq bound
  rw [ite_eq_right (by omega), ite_eq_right big] at form
  obtain ⟨back, move, pc, mem, regs, cursor, len, lo⟩ := h.shiftTwo size bound big
  have image := move.image h.image
  have mapped := image.mapped size (imageIndex coreRV64BuildSignatureScriptBase)
    rfl (by decide +kernel)
  obtain ⟨u, trace, jump, liveAt, writes⟩ :=
    writeTwo mapped (executable .buildSignature (by decide +kernel)) regs
      (mem.symm ▸ h.count) cursor len lo
  rw [← pc] at trace
  rw [mem] at writes
  have frame : Framed y.mem u.mem pushObject 32 := writes.symm ▸ twoBytes_frame _ _
  refine ⟨u, ?_, ?_, ?_, liveAt, h.saved.object frame, h.reads.trans ?_, image.trace trace⟩
  · rw [HeaderSteps, byWidth, ite_eq_right (by omega), ite_eq_right big]
    exact ⟨back, move, trace⟩
  · rw [headerLink, byWidth, ite_eq_right (by omega), ite_eq_right big]
    exact jump
  · rw [form, writes]
    exact twoBytes_header (h.first bound form) bound
  exact fun a n _ gap => frame a n gap

/-- Each signature at most 520 bytes leaves the entire independent header
in the inline object and reaches the correct next payload block. -/
theorem AtMarker.header (h : AtMarker script signature key ptr address array b z y)
    (initial : AtInsert signature array b z) (size : script.length ≤ 10000)
    (bound : signature.length ≤ 520) :
    ∃ u, AtHeader script signature array b y u := by
  by_cases direct : signature.length ≤ 75
  · exact ⟨y, h.short direct⟩
  by_cases mid : signature.length ≤ 255
  · exact h.medium initial size direct mid
  exact h.large size bound mid

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
