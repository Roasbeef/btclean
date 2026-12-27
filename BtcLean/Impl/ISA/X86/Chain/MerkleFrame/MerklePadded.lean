import BtcLean.Impl.ISA.X86.Chain.MerkleFrame.MerkleStage

/-!
  # The type `MerklePadded`

  This type belongs to `MerklePad.lean`:
  the last hash of an odd level in Core's merkle computation on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Merkle BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The vector holds an even level with the same next level as `xs`. -/
structure MerklePadded (p : Permissions) (H : Heap (UserData p)) (fs v b : Word) (n cap : Nat)
    (r : Nat → Word) (m : Memory) (xs : List Hash256) (f : Bool) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The constant one. -/
  u3 : u 3 = 1#64
  /-- The level. -/
  level : ∃ c size ys, MerkleStage p H fs v b n cap r m c size ys f u heap ∧ u 0 = c ∧
    u 2 = c + BitVec.ofNat 64 (32 * ys.length) ∧ ys.length % 2 = 0 ∧ xs.length ≤ ys.length ∧
    ys.length ≤ xs.length + 1 ∧ foldLevel ys = foldLevel xs

end BtcLean.Impl.ISA.X86.Chain
