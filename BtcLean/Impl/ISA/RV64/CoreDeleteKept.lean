import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.HeapScriptKeeps
import BtcLean.Impl.ISA.RV64.CoreDeleteBody

/-!
  # The record `DeleteKept`

  Bytes of the old script that the deletion keeps. They lie on the stack or in
  a block that is not the new script's.

  Checked claims: none. The module only states the type for `CoreDeleteAppend`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open X86 (Counts.value Counts.low)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m m1 m2 start : Memory} {sp cell back data src cur : Word}
  {mine news : List (Word × Nat)} {k cap : Nat} {g : Nat → Word} {out new : List UInt8}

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
