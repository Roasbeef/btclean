import BtcLean.Impl.ISA.RV64.VerifyKeyHashMarker

/-!
  # The first RV64 signature insertion

  The stack byte is outside the saved register area. The original
  signature pointer and its end come from the live interpreter array.

  Checked claims:
  * The three encodings reach the same insertion on an empty script.
  * The source byte is the head of the independent signature encoding.
  * The original operands and caller frame lie outside every write.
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

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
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

variable {n : Nat} {heap : Memory}

/-- The three possible local bytes lie in the same eight-byte scratch word. -/
theorem MarkArgs.scratch (h : MarkArgs r array m n t) :
    Framed m t.mem (builderFrame + 24) 8 := by
  rw [h.2.2.2.2.2.2, markerSlot, byWidth]
  split_ifs <;> intro a k gap
  · exact (gap.storeField 3 1 (by decide)).read_store _ _
  · exact (gap.storeField 4 1 (by decide)).read_store _ _
  exact (gap.storeField 6 1 (by decide)).read_store _ _

/-- Writes to the temporary byte slots preserve all nine saved registers
and the saved stack guard. -/
theorem BuilderSaved.scratch (h : BuilderSaved r m)
    (frame : Framed m heap (builderFrame + 24) 8) : BuilderSaved r heap := by
  unfold Framed at frame
  simpa (disch := exact away (by decide)) only [BuilderSaved, frame] using h

/-- The builder's frame is disjoint from the empty script at the call. -/
theorem BlankPush.beforeInsert (h : BlankPush m)
    (frame : Framed m heap builderFrame 128) : BlankPush heap := by
  unfold Framed at frame
  simpa (disch := exact away (by decide)) only [BlankPush, frame] using h

/-- The checked first insertion with the original signature length and bytes. -/
structure AtInsert (signature : List UInt8) (array : Word) (b z : State) : Prop where
  /-- The builder reaches the insertion by checked steps. -/
  trace : CheckedTrace permissions b z
  /-- Its registers, stack byte and link agree with the selected width. -/
  call : ∃ heap, MarkArgs b.regs array heap signature.length z
  /-- The source argument points to the first independent encoding byte. -/
  head : (Script.pushEncoding signature).head? = some (UInt8.ofBitVec (z.mem (z.regs 12)))
  /-- The original saved words and local guard are intact. -/
  saved : BuilderSaved b.regs z.mem
  /-- Every read outside the 128-byte frame keeps the builder entry value. -/
  frame : Framed b.mem z.mem builderFrame 128
  /-- The destination script is empty. -/
  blank : BlankPush z.mem
  /-- Both guard reads are still available at the nested call. -/
  guards : readLE z.mem 0xd04a98 8 = 0x6028 ∧ readLE z.mem 0x6028 8 = 0xc0ffee
  /-- The nested routine is installed at its linked address. -/
  image : Text.Mapped coreRV64PrevectorInsertBase coreRV64PrevectorInsert z.mem
  /-- All instruction fetches in the nested routine use executable bytes. -/
  exec : TextAccess permissions coreRV64PrevectorInsertBase coreRV64PrevectorInsert.size

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The builder reads the length of the original signature, constructs
the marker byte and calls the first insertion with its guard intact. -/
theorem AtBuilder.insertWith {ctx : LoopFrame}
    (h : AtBuilder hash signature key ptr address array t b ctx)
    (call : VectorAtSigCall hash signature key ptr address array s t ctx)
    (cellAt : readLE t.mem 0xd04a98 8 = 0x6028) (guardAt : readLE t.mem 0x6028 8 = 0xc0ffee)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ∃ z, AtInsert signature array b z := by
  have cell : readLE b.mem 0xd04a98 8 = 0x6028 :=
    (h.frame _ _ (away (by decide))).trans cellAt
  have guard : readLE b.mem 0x6028 8 = 0xc0ffee :=
    (h.frame _ _ (away (by decide))).trans guardAt
  have text := h.image
  have ex := h.exec
  rw [h.call.1] at text ex
  obtain ⟨contents, _, slots⟩ := h.store.contents
  have align : array.toNat % 8 = 0 := by have := slots.2.2.1; omega
  have read := slots.1.2.1
  obtain ⟨u, init, pc, kept, dst, zero, count, saved, written⟩ :=
    saveBuilder (r := b.regs) (array := array) (ptr := ptr) text ex h.liveRegs.1
      h.args.1 h.args.2 contents.head.1.1 contents.head.1.2.1
      ⟨align, by simpa using read.field 0 8 (by decide)⟩
      (Spend.rvSlot read align (by decide) (by decide) (by decide)) h.blank limit cell guard
  rw [← h.call.1] at init
  obtain ⟨z, put, args⟩ := placeMarker (init.mapped text ex.2) ex kept dst zero count limit
  rw [← pc] at put
  have trace := init.trans put
  have frame : Framed b.mem z.mem builderFrame 128 :=
    fun a k gap => (args.scratch _ _ (gap.storeField 24 8 (by decide))).trans (written a k gap)
  have image := call.active.image.trace (h.trace.trans trace)
  exact ⟨z, trace, ⟨_, args⟩, args.head limit, saved.scratch args.scratch, frame,
    h.blank.beforeInsert frame, ⟨(frame _ _ (away (by decide))).trans cell,
    (frame _ _ (away (by decide))).trans guard⟩,
    image.mapped size (imageIndex coreRV64PrevectorInsertBase) rfl (by decide +kernel),
    executable .prevectorInsert (by decide +kernel)⟩

/-- The helper's signature header supplies both actual vector reads,
and the linked builder passes the correct first byte by reference. -/
theorem AtBuilder.insert (h : AtBuilder hash signature key ptr address array t b)
    (call : AtSigCall hash signature key ptr address array s t)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ∃ z, AtInsert signature array b z := by
  obtain ⟨_, _, _, caller, _⟩ := call.active.caller
  exact h.insertWith call.toVector caller.cell caller.key size limit

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
