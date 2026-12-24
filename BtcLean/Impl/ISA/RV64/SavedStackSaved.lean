import BtcLean.Impl.ISA.RV64.SavedStackCopy

/-!
  # The frame of btcd's getStack on RV64

  This record lists the words that getStack keeps in its frame while makeslice
  runs. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words that getStack saves in its frame of 40 bytes and in the argument
slot above it. -/
structure Saved (m heap : Memory) (f ra st : Word) (n : Nat) : Prop where
  /-- Only the frame and the argument slot change. -/
  frame : Framed m heap f 56
  /-- The return link. -/
  link : readLE heap f 8 = ra
  /-- The number of items. -/
  count : readLE heap (f + 32) 8 = word n
  /-- The stack object. -/
  arg : readLE heap (f + 48) 8 = st
  /-- The return address of the caller is unchanged. -/
  outer : readLE heap (f + 40) 8 = readLE m (f + 40) 8

end BtcLean.Impl.ISA.RV64.SavedStack
