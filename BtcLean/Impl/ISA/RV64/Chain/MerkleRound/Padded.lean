import BtcLean.Impl.ISA.RV64.Chain.MerkleScan

/-!
  # The type `Padded`

  This type belongs to `MerkleRound.lean`:
  one level of Core's merkle computation on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- The vector holds an even level with the same next level as `xs`. -/
structure Padded (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v b : Word)
    (n cap : Nat) (r : Nat → Word) (m : Memory) (xs : List Hash256) (f : Bool) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The frame. -/
  saved : RootSaved p lib cell r heap
  /-- The level. -/
  level : ∃ c size ys, Level p H v b n cap r m c size ys heap ∧ RootRegs cell v c f r u ∧
    u 15 = c + BitVec.ofNat 64 (32 * ys.length) ∧ ys.length % 2 = 0 ∧ xs.length ≤ ys.length ∧
    ys.length ≤ xs.length + 1 ∧ foldLevel ys = foldLevel xs

end BtcLean.Impl.ISA.RV64.Chain
