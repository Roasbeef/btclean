import BtcLean.Impl.ISA.RV64.CoreDeleteBody

/-!
  # The bytes that FindAndDelete keeps on RV64

  The scan copies them to the new script.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions}

/-- Bytes of the old script that the deletion keeps. They lie on the stack
or in a block that is not the new script's. -/
structure DeleteKept (H : Heap (Data p)) (S : Word × Nat) (start : Memory)
    (mine : List (Word × Nat)) (sp src : Word) (new : List UInt8) : Prop where
  /-- Where they are. -/
  inside : ∃ b ∈ S :: mine, Part (src, new.length) b
  /-- They are not in the frame. -/
  frame : Apart (deleteRange sp) (src, new.length)
  /-- They were in use at the start. -/
  own : H.Owned start src new.length
  /-- Their values. -/
  bytes : ShaReply.argument start src (word new.length) = new
  /-- Counts are small. -/
  small : new.length < 2 ^ 29

end BtcLean.Impl.ISA.RV64.CoreSpend
