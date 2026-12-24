import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullBuilder
import BtcLean.Impl.ISA.RV64.VerifyKeyHashHeader

/-!
  # The RV64 prevector insert for OP_0

  Core inserts the OP_0 marker directly. The source of the insertion
  is the builder's local marker byte. Neither null pointer is dereferenced.

  Checked claims:
  * The builder reaches the first insertion with the actual zero byte.
  * The returned script object contains exactly the one-byte header.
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

/-- The helper's first frame lies wholly inside its nested scratch area. -/
theorem NullBuilder.scratch (h : NullBuilder hash array t b bits) :
    Framed t.mem b.mem deleteScratch 576 :=
  fun _ _ gap => h.frame _ _ (gap.storeField 336 240 (by decide))

/-- Reading the two null pointers in the first header causes the
builder to insert the zero marker in the empty script object. -/
theorem NullBuilder.insert (h : NullBuilder hash array t b bits)
    (call : NullSigCall hash key address array s t bits) (size : hash.length = 20) :
    ∃ z, AtInsert [] array b z := by
  have cell : readLE b.mem 0xd04a98 8 = 0x6028 :=
    (h.frame _ _ (away (by decide))).trans call.cell
  have guard : readLE b.mem 0x6028 8 = 0xc0ffee :=
    (h.frame _ _ (away (by decide))).trans call.guard
  have text := h.image.mapped size (imageIndex coreRV64BuildSignatureScriptBase)
    rfl (by decide +kernel)
  have ex := executable .buildSignature (by decide +kernel)
  have limit : ([] : List UInt8).length ≤ 520 := by decide
  obtain ⟨first, last, beginAt, endAt⟩ := call.header h.scratch
  obtain ⟨u, init, pc, kept, dst, zero, count, saved, written⟩ :=
    saveBuilder (r := b.regs) (array := array) (ptr := 0) text ex h.liveRegs.1
      h.args.1 h.args.2 first last beginAt endAt h.blank limit cell guard
  rw [← h.call.1] at init
  obtain ⟨z, put, args⟩ := placeMarker (init.mapped text ex.2) ex kept dst zero count limit
  rw [← pc] at put
  have trace := init.trans put
  have frame : Framed b.mem z.mem builderFrame 128 :=
    fun a k gap => (args.scratch _ _ (gap.storeField 24 8 (by decide))).trans (written a k gap)
  have image := h.image.trace trace
  exact ⟨z, trace, ⟨_, args⟩, args.head limit, saved.scratch args.scratch, frame,
    h.blank.beforeInsert frame, ⟨(frame _ _ (away (by decide))).trans cell,
    (frame _ _ (away (by decide))).trans guard⟩,
    image.mapped size (imageIndex coreRV64PrevectorInsertBase) rfl (by decide +kernel),
    executable .prevectorInsert (by decide +kernel)⟩

/-- The first linked insertion writes the entire OP_0 script header
and restores the builder's frame and saved registers. -/
theorem NullBuilder.marker (h : NullBuilder hash array t b bits)
    (entered : AtInsert [] array b z) (size : hash.length = 20) :
    ∃ y, Inserted 0 z y ∧ AtHeader (keyHashScript hash) [] array b y y := by
  obtain ⟨_, entry, link, held, dst, pos, src, _⟩ := entered.call
  have image := h.image.trace entered.trace
  have even : z.regs 1 &&& ~~~1 = z.regs 1 := by rw [link]; decide
  have byte : InsertByte (z.regs 12) := src.symm ▸ markerByte _
  obtain ⟨y, inserted⟩ := insertInline (k := 0) image.toScript (keyHashSmall size) entry even held.1 dst pos
    (.inl rfl) entered.blank.2.2.2.2 byte entered.guards.1 entered.guards.2
  have zero : y.mem pushObject = 0 := by
    have placed : y.mem pushObject = z.mem (z.regs 12) := inserted.byte
    rw [placed]
    exact congrArg UInt8.toBitVec (Option.some.inj entered.head.symm)
  exact ⟨y, inserted, ⟨rfl, inserted.back.1.trans link, inlineOne inserted.count zero,
    inserted.live held, inserted.saved entered.saved, (builderReads_frame entered.frame).trans
      inserted.reads, inserted.image image.toScript⟩⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
