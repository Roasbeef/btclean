import BtcLean.Impl.ISA.X86.CheckSigDeleteTailReserve

/-!
  # The short copy of the last FindAndDelete piece on x86-64

  The code copies at most 28 inline bytes to a new block.

  Checked claims:
  * The record lists what the copy needs in its registers and slots.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The conditions for the copy. -/
structure TailReady (p : Permissions) (m : Memory) (r : Nat → Word) (sp obj a : Word)
    (k : Nat) : Prop where
  /-- The code is mapped. -/
  code : Linked p m
  /-- The stack pointer. -/
  top : r 4 = sp
  /-- RAX: the new block. -/
  block : r 0 = a
  /-- The object holds the bytes. -/
  source : sp + 80#64 = obj
  /-- The number of bytes to copy. -/
  length : readLE m (sp + 8#64) 4 = word k
  /-- The request did not fail. -/
  nonzero : a ≠ 0
  /-- The bytes can be read. -/
  read : UserSpan p.readable obj k
  /-- The slots can be read. -/
  stack : UserSpan p.readable sp 80
  /-- The block can be written. -/
  write : UserSpan p.writable a k
  /-- The copy does not overlap. -/
  apart : DisjointRead a k obj k
  /-- The block misses the length slot. -/
  off : DisjointRead a k (sp + 8#64) 4

end BtcLean.Impl.ISA.X86.CheckSig
