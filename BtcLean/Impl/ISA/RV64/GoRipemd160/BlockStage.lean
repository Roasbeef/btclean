import BtcLean.Impl.ISA.Core.ShortHashPieces
import BtcLean.Impl.ISA.RV64.GoRipemd160.BlockData

/-!
  # The state between two blocks in btcd's RIPEMD-160 block function on RV64

  Checked claims:
  * The record names what holds at the head of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.Core.ShortHash (chaining)

/-- The state after `i` blocks. The function was called with the registers `r`, `n` bytes and a
slice of capacity `c`. -/
structure BlockStage (p : Permissions) (m : Memory) (r : Nat → Word) (n c i : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The function and its tables are in memory. -/
  data : BlockData p heap
  /-- The stack pointer after the entry. -/
  top : u 2 = r 2 - 72#64
  /-- The slots for the words. -/
  slots : u 5 = r 2 - 64#64
  /-- The number of compressed bytes. -/
  taken : u 6 = BitVec.ofNat 64 (64 * i)
  /-- The digest. -/
  state : u 10 = r 10
  /-- The next block, if there is one. -/
  chunk : 64 * i < n → u 11 = r 11 + BitVec.ofNat 64 (64 * i)
  /-- The number of remaining bytes. -/
  left : u 12 = BitVec.ofNat 64 (n - 64 * i)
  /-- The remaining capacity. -/
  cap : u 13 = BitVec.ofNat 64 (c - 64 * i)
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The saved return address. -/
  link : readLE heap (r 2 - 72#64) 8 = r 1
  /-- The chaining words. -/
  words : chaining heap (r 10) =
    ShortHash.ripemd160.rounds (chaining m (r 10)) (slice m (r 11) (64 * i))
  /-- The memory that differs. -/
  changes : Changes [(r 2 - 72#64, 72), (r 2 + 8#64, 32), (r 10, 20)] m heap

end BtcLean.Impl.ISA.RV64.GoRipemd160
