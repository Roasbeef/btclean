import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullCapacity
import BtcLean.Impl.ISA.RV64.VerifyKeyHashInlineReturn

/-!
  # Returning the one-byte OP_0 object on RV64

  The measured zero-count suffix move preserves the object. The next
  branch stores the same count and returns without reading memory at
  address zero. Its payload-copy relation has zero iterations.

  Checked claims:
  * The builder checks its guard and restores the original link.
  * The returned object is exactly the independent empty push encoding.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept access imageIndex executable)
open Core.SequencePool (reader)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {address array bits : Word}
  {r q : Nat → Word} {m heap : Memory} {s t u v w b y z out : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The null interval needs only the linked empty suffix move and
the checked size update before the builder returns to EvalChecksig. -/
theorem NullBuilder.payload (h : NullBuilder hash array t b bits)
    (entered : AtInsert [] array b z) (head : AtHeader (keyHashScript hash) [] array b y y)
    (branch : AtCapacity [] 0 b y v) (size : hash.length = 20) :
    ∃ out, InlinePayload b.regs 0 0 v out := by
  obtain ⟨back, ready⟩ := branch.inline head (keyHashSmall size) (by decide)
  have same := ready.mem.trans branch.mem
  have image : ImageAt hash back.mem := same.symm ▸ head.image
  have saved : BuilderSaved b.regs back.mem := same.symm ▸ head.saved
  have guard : readLE back.mem 0x6028 8 = 0xc0ffee := by rw [same]; exact head.guard entered
  have code := image.mapped size (imageIndex coreRV64BuildSignatureScriptBase)
    rfl (by decide +kernel)
  have ex := executable .buildSignature (by decide +kernel)
  obtain ⟨a, update, pc, regs, mem⟩ := countNullPayload code ex ready.regs ready.cursor
    (by rw [same]; exact head.inlineBytes.1)
  rw [← ready.pc] at update
  have frame : Framed back.mem a.mem pushObject 32 := mem.symm ▸ countFrame _ _
  have even : b.regs 1 &&& ~~~1 = b.regs 1 := by rw [h.call.2]; decide
  have finish := returnPayload (update.mapped code ex.2) ex regs (saved.object frame)
    h.liveRegs.1 even ((frame _ _ (away (by decide))).trans guard)
  rw [← pc] at finish
  obtain ⟨pre, out, steps, ret, last, link, abi, obj, heap⟩ := Returns.prepend update finish
  refine ⟨out, back, ready, ⟨pre, out, steps, ret, last, rfl⟩, ⟨link, abi, obj⟩, ?_⟩
  rw [heap, mem]
  exact ⟨fun _ _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩

omit supplied in
/-- With a zero-length source the returned inline object contains
one zero byte, the complete independent push for an empty signature. -/
theorem nullPayloadScript (body : InlinePayload b.regs 0 0 v out)
    (branch : AtCapacity [] 0 b y v)
    (header : InlineHeader y.mem (Spend.signatureHeader [])) :
    PatternAt out.mem pushObject (Script.pushEncoding []).length ∧
    Core.ScriptRange out.mem pushObject (pushObject + word (Script.pushEncoding []).length)
      (Script.pushEncoding []) := by
  obtain ⟨back, ready, written⟩ := body
  have same := ready.mem.trans branch.mem
  refine ⟨⟨by decide, by decide, written.count (away (by decide)) (by decide),
    rfl, fun large => ((by decide : ¬28 < 1) large).elim⟩, ?_⟩
  apply written.range (signature := []) (by decide) rfl
  · rw [same]
    exact header.2
  · exact ⟨rfl, by decide, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  · exact away (by decide)
  · exact away (by decide)
  decide

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
