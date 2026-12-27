import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The type `WtxRegs`

  This type belongs to `WitnessLeaves.lean`:
  Core's `BlockWitnessMerkleRoot` on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers of the function with a vector of `n` hashes at `c` and the records of the
transactions at `b`. -/
structure WtxRegs (b c : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 152#64
  /-- The place of the result. -/
  u12 : u 12 = r 7
  /-- The new block. -/
  u3 : u 3 = c
  /-- The end of the hashes. -/
  u5 : u 5 = c + BitVec.ofNat 64 (32 * n)
  /-- The end of the block. -/
  u14 : u 14 = c + BitVec.ofNat 64 (32 * n)
  /-- The records of the transactions. -/
  u13 : u 13 = b
  /-- The number of transactions. -/
  u15 : u 15 = BitVec.ofNat 64 n
  /-- The direction flag is clear. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Chain
