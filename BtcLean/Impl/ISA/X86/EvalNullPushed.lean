import BtcLean.Impl.ISA.X86.EvalEmptyPush
import BtcLean.Impl.ISA.X86.EvalInitialPublished

/-!
  # The x86-64 interpreter after a null push grew its stack

  The state at the ordinary continuation once a zero-length push has
  moved the stack to a larger header array.

  Checked claims:
  * The new array represents the old items followed by an empty item.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation beforeMove)
open StackItems (Items withItems withRegion Contents Backed)
open Sequence

set_option maxRecDepth 65536

/-- The empty insertion has passed the depth check with one more slot
and twice the capacity. -/
structure NullPushed (p : Permissions) (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (base low sp fs err ret stop array buf : Word) (cap : Nat) (cursor : Word)
    (items : Items) (t : State) : Prop where
  /-- The depth check has reached the ordinary continuation. -/
  pc : t.pc = base + 723
  /-- The incoming thread base is unchanged. -/
  tls : t.fsBase = fs
  /-- The original frame and script are still selected. -/
  regs : Live sp (r 6) t.regs
  /-- The caller can return with the original saved state. -/
  frame : Frame p live r m low sp fs err ret stop t.mem
  /-- The vector fields give the new depth and capacity. -/
  head : Output.Header t.mem (r 7) array (spareSlot array (items.length + 1))
    (spareSlot array (2 * items.length))
  /-- The new array stores a null header after all earlier items. -/
  stored : Entries p (withBuffer live buf cap) t.mem array (2 * items.length)
    (items ++ [(0, [])])
  /-- The temporary vector is unchanged. -/
  reader : Output.Holds t.mem (sp + 288#64) buf (buf + word cap) []
  /-- The cursor still follows the empty token. -/
  iter : readLE t.mem (sp + 184#64) 8 = cursor

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
