import BtcLean.Impl.ISA.RV64.Chain.BlockLeaves

/-!
  # The type `WitnessRegs`

  This type belongs to `WitnessLeaves.lean`:
  Core's `BlockWitnessMerkleRoot` on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- The registers with a vector of `n` hashes at `c`. -/
structure WitnessRegs (cell c : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- The new block. -/
  u19 : u 19 = c
  /-- The place of the result. -/
  u20 : u 20 = r 10
  /-- The place of the flag. -/
  u21 : u 21 = r 12
  /-- The end of the block. -/
  u22 : u 22 = c + BitVec.ofNat 64 (32 * n)
  /-- The address of the guard. -/
  u23 : u 23 = cell
  /-- The end of the hashes. -/
  u24 : u 24 = c + BitVec.ofNat 64 (32 * n)
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
