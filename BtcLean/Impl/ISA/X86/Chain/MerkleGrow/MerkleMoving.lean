import BtcLean.Impl.ISA.X86.Chain.MerkleFrame.MerkleStage

/-!
  # The type `MerkleMoving`

  This type belongs to `MerkleGrow.lean`:
  the move of a full vector in Core's merkle computation on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function has stored the new hash and copied `i` of the `k` old ones from `c` to `d`. The
memory was `start` before that, and the registers were `w`. -/
structure MerkleMoving (p : Permissions) (fs v c d : Word) (k : Nat) (r w : Nat → Word)
    (m start : Memory) (i : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- Only the new block and the stack have changed. -/
  old : Changes [(d, 64 * k), (r 4 - 72#64 - 4208#64, 4208)] start heap
  /-- The copied hashes. -/
  copied : Copy start heap d c (32 * i)
  /-- The new hash. -/
  last : Copy start heap (d + BitVec.ofNat 64 (32 * k)) (c + BitVec.ofNat 64 (32 * (k - 1))) 32
  /-- The end of the block. -/
  full : readLE heap (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * k)
  /-- The new block. -/
  u0 : u 0 = d
  /-- The next place in the new block. -/
  u1 : u 1 = d + BitVec.ofNat 64 (32 * i)
  /-- The next old hash. -/
  u6 : u 6 = c + BitVec.ofNat 64 (32 * i)
  /-- The old block. -/
  u8 : u 8 = c
  /-- The size of the new block. -/
  u10 : u 10 = BitVec.ofNat 64 (64 * k)
  /-- The place of the new hash. -/
  u13 : u 13 = d + BitVec.ofNat 64 (32 * k)
  /-- The other registers. -/
  kept : Keeps [3, 4, 5, 12, 14, 15] u w
  /-- The direction flag is clear. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Chain
