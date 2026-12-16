import BtcLean.Impl.ISA.X86.EvalPubKeyShortCopy
import BtcLean.Impl.ISA.X86.EvalPubKeyShortLeft
import BtcLean.Impl.ISA.X86.EvalPubKeyShortRight
import BtcLean.Impl.ISA.X86.EvalPubKeyShortAlignLeft
import BtcLean.Impl.ISA.X86.EvalPubKeyShortAlignRight

/-!
  # The checked outer stores and alignment loops for both DER fields

  Eight-byte payloads finish after the outer stores. For larger
  integers the first aligned destination starts the remaining loop.

  Checked claims:
  * The two concrete parser sites fill their respective slots with
    exactly the right-aligned significant fields.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {a : List UInt8}

/-- The left checked copy accepts every measured length between
eight and 32 bytes and returns the full compact field. -/
theorem CopiesSlot.largeLeft (lo : 8 ≤ a.length) (hi : a.length ≤ 32) : CopiesSlot true a := by
  intro p m f r base sp fs data off code ex src start count dst read write source zero gap aligned
  obtain ⟨ok, x, one, pc, mem, thread, _, ptr, n, stack, addr, six, seven, target,
    x12, x13, x14, x15⟩ :=
    wideFirst (f := f) (fs := fs) code ex src read start count dst write lo hi
  have text := (outerWords_prefix source zero gap lo hi).frame.mapped
    (Payload.textAway write ex) code
  obtain ⟨_, y, two, site, heap, kept, cursor⟩ :=
    alignWideFirst (f := x.flags) (fs := x.fsBase) text ex ptr n target aligned lo hi
  erw [← pc, ← mem] at two
  have next : CheckedTrace p x y := two
  obtain ⟨_, z, three, done, last, frame, value, z4, z5, z12, z13, z14, z15, args⟩ :=
    cursor.finish (f := y.flags) (fs := y.fsBase) code ex read write source zero gap lo hi
  erw [← site, ← heap] at three
  refine ⟨ok, z, one.trans (next.trans three), done, last.trans (kept.trans thread),
    frame, value, z4.trans stack, z5.trans addr, z12.trans x12, z13.trans x13,
    z14.trans x14, z15.trans x15, ?_⟩
  exact ⟨args.1.trans six, args.2.trans seven⟩

/-- The right checked copy accepts every measured length between
eight and 32 bytes and returns the full compact field. -/
theorem CopiesSlot.largeRight (lo : 8 ≤ a.length) (hi : a.length ≤ 32) : CopiesSlot false a := by
  intro p m f r base sp fs data off code ex src start count dst read write source zero gap aligned
  obtain ⟨ok, x, one, pc, mem, thread, _, marker, target, stack, addr, n, ptr,
    x12, x13, x14, x15⟩ :=
    wideSecond (f := f) (fs := fs) code ex src read start count dst write lo hi
  have text := (outerWords_prefix source zero gap lo hi).frame.mapped
    (Payload.textAway write ex) code
  obtain ⟨_, y, two, site, heap, kept, cursor⟩ :=
    alignWideSecond (f := x.flags) (fs := x.fsBase) text ex ptr n target aligned lo hi
  erw [← pc, ← mem] at two
  have next : CheckedTrace p x y := two
  obtain ⟨_, z, three, done, last, frame, value, z4, z5, z12, z13, z14, z15, args⟩ :=
    cursor.finish (f := y.flags) (fs := y.fsBase) code ex read write source zero gap lo hi
  erw [← site, ← heap] at three
  refine ⟨ok, z, one.trans (next.trans three), done, last.trans (kept.trans thread),
    frame, value, z4.trans stack, z5.trans addr, z12.trans x12, z13.trans x13,
    z14.trans x14, z15.trans x15, ?_⟩
  exact Eq.trans args marker

end BtcLean.Impl.ISA.X86.Eval.PubKey
