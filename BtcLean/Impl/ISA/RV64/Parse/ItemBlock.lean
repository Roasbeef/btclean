import BtcLean.Impl.ISA.RV64.Parse.RowsGrow

/-!
  # A new vector of bytes in Core on RV64

  A vector of bytes has three words: the start, the end and the end of its
  block. After the first growth the end is also the end of the block.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open CoreSpend (Data)
open Chain Wide

/-- The vector at `o` has a new block of `n` bytes at `d`. -/
structure ItemBlock {p : Permissions} (H : Heap (Data p)) (m : Memory) (o d : Word) (n : Nat)
    (heap : Memory) : Prop where
  /-- The start. -/
  first : readLE heap o 8 = d
  /-- The end. -/
  last : readLE heap (o + 8#64) 8 = d + BitVec.ofNat 64 n
  /-- The end of the block. -/
  stop : readLE heap (o + 16#64) 8 = d + BitVec.ofNat 64 n
  /-- The block. -/
  block : RowBlock H m d n heap

end BtcLean.Impl.ISA.RV64.Parse
