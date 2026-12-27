import BtcLean.Impl.ISA.Core.ShaPieces
import BtcLean.Impl.ISA.X86.GoSha256.BlockData
import BtcLean.Impl.ISA.X86.Wide.Call

/-!
  # The state between two blocks in btcd's SHA-256 block function on x86-64

  Checked claims:
  * The record names what holds at the head of the loop.
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (chaining rounds slice)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open Wide

/-- The register of a chaining word. -/
def word (k : Nat) : Nat := match k with
  | 0 => 2
  | 1 => 6
  | 2 => 8
  | 3 => 9
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | _ => 13

/-- The state after `i` of the `n` blocks. The function was called with the registers `r` and
a slice of capacity `c`. -/
structure BlockStage (p : Permissions) (m : Memory) (r : Nat → Word) (n c i : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The function and its constants are in memory. -/
  data : BlockData p heap
  /-- The stack pointer after the entry. -/
  top : u 4 = r 4 - 344#64
  /-- The digest. -/
  state : u 0 = r 0
  /-- The next block, if there is one. -/
  chunk : i < n → u 3 = r 3 + BitVec.ofNat 64 (64 * i)
  /-- The number of remaining bytes. -/
  left : u 1 = BitVec.ofNat 64 (64 * (n - i))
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
  words : ∀ k < 8, (u (word k)).truncate 32 =
    (rounds (chaining m (r 0)) (slice m (r 3) (64 * i)))[k]!.toBitVec
  /-- The memory that differs. -/
  changes : Changes [(r 4 - 344#64, 344), (r 4 + 8#64, 32)] m heap

end BtcLean.Impl.ISA.X86.GoSha256
