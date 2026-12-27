import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.HashPairs
import BtcLean.Impl.ISA.RV64.Chain.RowWords

/-!
  # The type `Full`

  This type belongs to `GrowHashes.lean`:
  appending to a full row of hashes in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- What the caller provides. The vector at `v` holds `n` hashes in a block for
`cap` hashes at `b`. -/
structure Full (p : Permissions) (H : Heap (Data p)) (v b : Word) (n cap : Nat) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4208#64, 4208)
  /-- The vector object. -/
  vector : Owned p.readable p.writable 8 (v, 24)
  /-- The block. -/
  block : Owned p.readable p.writable 16 (b, 32 * cap)
  /-- The new hash. -/
  source : Shown p.readable 1 (r 12, 32)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4208#64) 4208
  /-- So is the object. -/
  vectorTaken : H.Owned m v 24
  /-- So is the new hash. -/
  sourceTaken : H.Owned m (r 12) 32
  /-- The block is live. -/
  live : H.block m b (32 * cap)
  /-- The ranges are apart. -/
  one : Apart (r 2 - 4208#64, 4208) (v, 24)
  /-- The same for the block. -/
  two : Apart (r 2 - 4208#64, 4208) (b, 32 * cap)
  /-- The same for the object and the block. -/
  three : Apart (v, 24) (b, 32 * cap)
  /-- The new hash is not on the stack of the function. -/
  four : Apart (r 2 - 4208#64, 4208) (r 12, 32)
  /-- There is a hash. -/
  some : 0 < n
  /-- The hashes fit the block. -/
  fit : n ≤ cap
  /-- The block does not wrap around the address space. -/
  wrap : b.toNat + 32 * cap < 2 ^ 64
  /-- It is a block. -/
  nonzero : b ≠ 0#64
  /-- The new block is not too large. -/
  small : 64 * n ≤ largeLimit
  /-- The first field. -/
  first : readLE m v 8 = b
  /-- The second field. -/
  last : readLE m (v + 8#64) 8 = b + BitVec.ofNat 64 (32 * n)
  /-- The third field. -/
  full : readLE m (v + 16#64) 8 = b + BitVec.ofNat 64 (32 * cap)
  /-- The function gets the vector and the end of the hashes. -/
  r10 : r 10 = v
  /-- See above. -/
  r11 : r 11 = b + BitVec.ofNat 64 (32 * n)

end BtcLean.Impl.ISA.RV64.Chain
