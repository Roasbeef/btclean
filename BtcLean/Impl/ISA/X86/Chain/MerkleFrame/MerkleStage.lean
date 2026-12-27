import BtcLean.Impl.ISA.X86.Chain.MerkleFrame.MerkleRegs
import BtcLean.Impl.ISA.X86.Chain.MerkleFrame.MerkleSite
import BtcLean.Impl.ISA.X86.Chain.SetFrame.InsertSaved

/-!
  # The type `MerkleStage`

  This type belongs to `MerkleFrame.lean`:
  the state of Core's merkle computation on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Level)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The vector holds the level `xs` in a block for `size` hashes at `c`. `f` tells whether two
neighbours were equal so far. -/
structure MerkleStage (p : Permissions) (H : Heap (UserData p)) (fs v b : Word) (n cap : Nat)
    (r : Nat → Word) (m : Memory) (c : Word) (size : Nat) (xs : List Hash256) (f : Bool)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- The level. -/
  level : Level (user p) H v b n cap (callView r) m c size xs heap
  /-- The registers. -/
  regs : MerkleRegs v f r u

end BtcLean.Impl.ISA.X86.Chain
