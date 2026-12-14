import BtcLean.Impl.ISA.RV64.EvalDupSetup

/-!
  # The RV64 caller frame at the OP_DUP growth call

  The temporary occupies bytes 648 through 671. Both the
  saved registers and the loop's exit fields lie outside it.

  Checked claims:
  * The handler retains the reader, alternate stack, caller and
    guard through the allocation and copy.
  * It preserves the entire inherited stack, including the item
    whose independent copy the helper will insert.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn finish limit : Word} {s t u : State} {bytes : List UInt8}

open Payload.Sequence (Context Inherited protect protectSpan retain)
open StackItems (withItems withRegion)
variable {data stop guard canary : Word}

variable {heap out saved : Memory} {items : StackItems.Items} {count : Nat}

/-- A field disjoint from the temporary and contained in the
interpreter frame has its original value at growth entry. -/
theorem slotRead (kept : Heap.Preserved live (sp + 648) 24 heap out)
    (span : Span live sp 1744) (off : Word) (fits : off.toNat + 8 ≤ 1744)
    (gap : off.toNat + 8 ≤ 648 ∨ 672 ≤ off.toNat) :
    readLE out (sp + off) 8 = readLE heap (sp + off) 8 := by
  apply kept _ _ (by simpa using span.field off.toNat 8 fits)
  apply DisjointRead.atOffsets
  intro i
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  change 24 ≤ (2 ^ 64 - 648 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
  omega

/-- Every guard and saved value needed to return from EvalScript
survives writing the temporary inside its frame. -/
theorem exitAfter (copy : Eval.Copy.Site p live m r base sp guard canary)
    (exit : ExitFrame p saved heap base sp guard canary r)
    (image : Text.Mapped base coreRV64EvalScript out)
    (kept : Heap.Preserved live (sp + 648) 24 heap out) :
    ExitFrame p saved out base sp guard canary r := by
  obtain ⟨read, ptr, gap, sep, valid, value, outside, away⟩ := exit.check
  have slot := slotRead kept copy.reserved.frame
  refine ⟨image, exit.exec, exit.access, exit.aligned, exit.stack, exit.link,
    ⟨read, (kept _ _ copy.cell (gap.storeField 648 24 (by decide))).trans ptr, gap, sep,
      valid, (kept _ _ copy.copy.key.1 (outside.storeField 648 24 (by decide))).trans value,
      outside, away⟩, exit.saved, ?_, exit.out, ?_, ?_, ?_⟩
  · intro off lo hi
    exact (slot off hi (by omega)).trans (exit.kept off lo hi)
  · exact (slot _ (by decide) (by decide)).trans exit.alt
  · exact (slot _ (by decide) (by decide)).trans exit.last
  exact (slot _ (by decide) (by decide)).trans exit.empty

/-- The temporary is inside the caller's frame. Its stores cannot
change the occupied array, its payload bytes or the stack header. -/
theorem inheritedAfter (copy : Eval.Copy.Site p live m r base sp guard canary)
    (h : Inherited p live heap r items array count)
    (kept : Heap.Preserved (protect live items array count) (sp + 648) 24 heap out) :
    Inherited p live out r items array count := by
  obtain ⟨contents, owned, slots⟩ := h.contents
  have gap := copy.reserved.frame.field 648 24 (by decide)
  have object := copy.reserved.away.flip.storeField 648 24 (by decide)
  have data := owned.protectedReads (out := out) (m := heap) fun _ _ span apart =>
    kept _ _ (span.mono fun _ hx => .inl hx) (apart _ _ gap)
  refine ⟨h.pos, h.fits, h.header.after ?_,
    ⟨contents.after (StackItems.headersOfReads ?_) data, owned, slots⟩, h.position, h.marker⟩
  · intro i hi
    exact kept _ _ (protectSpan (copy.copy.stackVec.1.field i 8 hi)) (object.field i 8 hi)
  intro i k fit
  have bound := fit.trans (Nat.mul_le_mul_left 24 h.fits)
  exact kept _ _ ((StackItems.regionSpan _ slots.2.1.1).field _ _ bound)
    ((slots.apart (StackItems.prior _ gap)).flip.field _ _ bound)

end BtcLean.Impl.ISA.RV64.Eval.Dup
