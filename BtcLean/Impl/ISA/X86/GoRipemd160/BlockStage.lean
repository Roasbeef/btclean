import BtcLean.Impl.ISA.Core.ShortHashPieces
import BtcLean.Impl.ISA.X86.GoRipemd160.BlockData
import BtcLean.Impl.ISA.X86.Wide.Call

/-!
  # The state between two blocks in btcd's RIPEMD-160 block function on x86-64

  Checked claims:
  * The record names what holds at the head of the loop.
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.Core.ShortHash (chaining)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open Wide

/-- The state after `i` blocks. The function was called with the registers `r`, `n` bytes and a
slice of capacity `c`. -/
structure BlockStage (p : Permissions) (m : Memory) (r : Nat → Word) (n c i : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The function and its tables are in memory. -/
  data : BlockData p heap
  /-- The stack pointer after the entry. -/
  top : u 4 = r 4 - 144#64
  /-- The digest. -/
  state : u 0 = r 0
  /-- The number of compressed bytes. -/
  taken : u 2 = BitVec.ofNat 64 (64 * i)
  /-- The next block, if there is one. -/
  chunk : 64 * i < n → u 3 = r 3 + BitVec.ofNat 64 (64 * i)
  /-- The number of remaining bytes. -/
  left : u 1 = BitVec.ofNat 64 (n - 64 * i)
  /-- The remaining capacity. -/
  cap : u 7 = BitVec.ofNat 64 (c - 64 * i)
  /-- The goroutine and the zero vector. -/
  kept : Keeps [14, 46, 47] u r
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The saved frame pointer. -/
  base : readLE heap (r 4 - 8#64) 8 = r 5
  /-- The saved address of the digest. -/
  spill : readLE heap (r 4 + 8#64) 8 = r 0
  /-- The chaining words. -/
  words : chaining heap (r 0) =
    ShortHash.ripemd160.rounds (chaining m (r 0)) (slice m (r 3) (64 * i))
  /-- The memory that differs. -/
  changes : Changes [(r 4 - 144#64, 144), (r 4 + 8#64, 32), (r 0, 20)] m heap

end BtcLean.Impl.ISA.X86.GoRipemd160
