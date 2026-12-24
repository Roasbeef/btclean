import BtcLean.Impl.ISA.X86.CheckSigDeleteBody

/-!
  # The source bytes of a FindAndDelete copy on x86-64

  A step copies bytes that must not change while it runs.

  Checked claims:
  * The bytes lie outside the frame and outside the new block.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- Bytes that a step may copy while the frame and the result change. -/
structure DeleteSource (p : Permissions) (m : Memory) (sp src data : Word) (cap : Nat)
    (new : List UInt8) : Prop where
  /-- They can be read. -/
  read : UserSpan p.readable src new.length
  /-- They are not in the frame. -/
  frame : Apart (deleteRange sp) (src, new.length)
  /-- They are not in the new script's block. -/
  block : 28 < cap → Apart (data, cap) (src, new.length)
  /-- Their values. -/
  bytes : ShaReply.argument m src (word new.length) = new

end BtcLean.Impl.ISA.X86.CheckSig
