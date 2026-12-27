import BtcLean.Impl.ISA.X86.Chain.MerkleFrame.MerkleStage

/-!
  # The type `MerkleRound`

  This type belongs to `MerkleRound.lean`:
  one level of Core's merkle computation on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide

/-- The state at the start of a round. -/
structure MerkleRound (p : Permissions) (H : Heap (UserData p)) (fs v b : Word) (n cap : Nat)
    (r : Nat → Word) (m : Memory) (xs : List Hash256) (f : Bool) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The constant one. -/
  u3 : u 3 = 1#64
  /-- The level. -/
  level : ∃ c size, MerkleStage p H fs v b n cap r m c size xs f u heap ∧ u 8 = c ∧
    u 13 = c + BitVec.ofNat 64 (32 * xs.length)
  /-- The number of bytes. -/
  u9 : u 9 = BitVec.ofNat 64 (32 * xs.length)
  /-- The number of hashes. -/
  u11 : u 11 = BitVec.ofNat 64 xs.length
  /-- The number of hashes, once more. -/
  u6 : u 6 = BitVec.ofNat 64 xs.length

end BtcLean.Impl.ISA.X86.Chain
