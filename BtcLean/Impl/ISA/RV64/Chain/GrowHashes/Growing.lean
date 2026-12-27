import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.HashPairs
import BtcLean.Impl.ISA.RV64.Chain.RowWords

/-!
  # The type `Growing`

  This type belongs to `GrowHashes.lean`:
  appending to a full row of hashes in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- The registers between the parts of the function. -/
structure Growing (cell v b : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 112#64
  /-- The vector. -/
  u20 : u 20 = v
  /-- The old block. -/
  u21 : u 21 = b
  /-- The place of the new hash in the old block. -/
  u22 : u 22 = b + BitVec.ofNat 64 (32 * n)
  /-- The end of the old hashes. -/
  u23 : u 23 = b + BitVec.ofNat 64 (32 * n)
  /-- The address of the guard. -/
  u25 : u 25 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
