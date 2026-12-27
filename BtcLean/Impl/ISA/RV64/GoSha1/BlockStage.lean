import BtcLean.Impl.ISA.Core.ShortHashPieces
import BtcLean.Impl.ISA.RV64.GoSha1.BlockPass

/-!
  # The state between two blocks in btcd's SHA-1 block function on RV64

  Checked claims:
  * The record names what holds at the head of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.Core.ShortHash (chaining)
open BtcLean.Impl.ISA.RV64.Reflect

/-- The state after `i` of the `n` blocks at `s`. The function was called with the registers
`r`, the digest at `d` and a slice of capacity `c`. -/
structure BlockStage (p : Permissions) (m : Memory) (r : Nat → Word) (d s : Word) (n c i : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The function is in memory. -/
  code : blockCode.Loaded p heap
  /-- The stack pointer after the entry. -/
  top : u 2 = r 2 - 72#64
  /-- The slots for the message schedule. -/
  slots : u 5 = r 2 - 64#64
  /-- The digest. -/
  state : u 10 = d
  /-- The next block, if there is one. -/
  chunk : i < n → u 11 = s + BitVec.ofNat 64 (64 * i)
  /-- The number of remaining bytes. -/
  left : u 12 = BitVec.ofNat 64 (64 * (n - i))
  /-- The remaining capacity. -/
  cap : u 13 = BitVec.ofNat 64 (c - 64 * i)
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The saved return address. -/
  link : readLE heap (r 2 - 72#64) 8 = r 1
  /-- The chaining words. -/
  words : ∀ k < 5, (u (word k)).truncate 32 =
    (ShortHash.sha1.rounds (chaining m d) (slice m s (64 * i)))[k]!.toBitVec
  /-- The memory that differs. -/
  changes : Changes [(r 2 - 72#64, 72), (r 2 + 8#64, 32)] m heap

end BtcLean.Impl.ISA.RV64.GoSha1
