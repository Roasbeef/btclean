import BtcLean.Impl.ISA.RV64.Chain.MerkleRound

/-!
  # The type `Bottom`

  This type belongs to `MerkleRoot.lean`:
  Core's `ComputeMerkleRoot` on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- The rounds are over. The vector holds at most one hash. -/
structure Bottom (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v b : Word)
    (n cap : Nat) (r : Nat → Word) (m : Memory) (xs : List Hash256) (f : Bool) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The frame. -/
  saved : RootSaved p lib cell r heap
  /-- The level. -/
  level : ∃ c size ys, Level p H v b n cap r m c size ys heap ∧ ys.length ≤ 1 ∧ u 18 = c ∧
    u 26 = c + BitVec.ofNat 64 (32 * ys.length) ∧
    (computeMerkleRoot ys).1 = (computeMerkleRoot xs).1
  /-- The flag. -/
  flag : r 12 ≠ 0#64 → u 20 = if f || (computeMerkleRoot xs).2 then 1#64 else 0#64
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 112#64
  /-- The place of the flag. -/
  u21 : u 21 = r 12
  /-- The place of the result. -/
  u22 : u 22 = r 10
  /-- The address of the guard. -/
  u24 : u 24 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
