import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The type `LeavesRegs`

  This type belongs to `BlockLeaves.lean`:
  Core's `BlockMerkleRoot` on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers of the function with a vector of `n` hashes at `c`. -/
structure LeavesRegs (c : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 120#64
  /-- The place of the result. -/
  u5 : u 5 = r 7
  /-- The place of the flag. -/
  u12 : u 12 = r 2
  /-- The new block. -/
  u7 : u 7 = c
  /-- The end of the hashes. -/
  u13 : u 13 = c + BitVec.ofNat 64 (32 * n)
  /-- The end of the block. -/
  u15 : u 15 = c + BitVec.ofNat 64 (32 * n)
  /-- The direction flag is clear. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Chain
