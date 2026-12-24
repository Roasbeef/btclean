import BtcLean.Impl.ISA.Changes

/-!
  # The fields of a script object with a heap block

  The object holds the block's address, its capacity and the length
  biased by 29. While a script grows, the block can already exist before
  its length passes 28.

  Checked claims:
  * The fields survive every change that misses the object.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The object at `obj` uses `n` of the `cap` bytes at `data`. -/
structure ScriptBlock (m : Memory) (obj data : Word) (cap n : Nat) : Prop where
  /-- The biased length. -/
  size : readLE m (obj + 28#64) 4 = word (n + 29)
  /-- The address of the block. -/
  ptr : readLE m obj 8 = data
  /-- The capacity. -/
  room : readLE m (obj + 8#64) 4 = word cap
  /-- The bytes fit. -/
  fits : n ≤ cap
  /-- Counts are 32-bit integers. -/
  small : cap < 2 ^ 31

variable {m heap : Memory} {obj data : Word} {cap n : Nat} {rs : List (Word × Nat)}

/-- Changes elsewhere preserve the fields. -/
theorem ScriptBlock.after (h : ScriptBlock m obj data cap n) (keep : Changes rs m heap)
    (gap : Clear rs obj 32) : ScriptBlock heap obj data cap n :=
  ⟨(keep.read (gap.field 28 4 (by decide))).trans h.size,
    (keep.read fun r mem i lt => gap r mem i (by omega)).trans h.ptr,
    (keep.read (gap.field 8 4 (by decide))).trans h.room, h.fits, h.small⟩

end BtcLean.Impl.ISA
