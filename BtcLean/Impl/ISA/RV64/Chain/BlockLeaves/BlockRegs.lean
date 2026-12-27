import BtcLean.Impl.ISA.RV64.Chain.Leaves
import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
  # The type `BlockRegs`

  This type belongs to `BlockLeaves.lean`:
  Core's `BlockMerkleRoot` on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- The registers with a vector of `n` hashes at `c`. -/
structure BlockRegs (cell c : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 144#64
  /-- The place of the result. -/
  u18 : u 18 = r 10
  /-- The new block. -/
  u19 : u 19 = c
  /-- The place of the flag. -/
  u20 : u 20 = r 12
  /-- The end of the block. -/
  u21 : u 21 = c + BitVec.ofNat 64 (32 * n)
  /-- The address of the guard. -/
  u22 : u 22 = cell
  /-- The end of the hashes. -/
  u23 : u 23 = c + BitVec.ofNat 64 (32 * n)
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 24, 25, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
