import BtcLean.Impl.ISA.RV64.Chain.MerkleStore

/-!
  # The type `Places`

  This type belongs to `Leaves.lean`:
  A new vector with the leaves of a merkle tree on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- The places for the results at `R` and `F`, apart from the stack `S`. A null
pointer `F` means that the caller does not ask for the flag. -/
structure Places (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (R F : Word)
    (m : Memory) : Prop where
  /-- The stack is in use. -/
  stack : H.Owned m S.1 S.2
  /-- The place of the root. -/
  result : Owned p.readable p.writable 1 (R, 32)
  /-- It is in use. -/
  taken : H.Owned m R 32
  /-- It is not on the stack. -/
  gap : Apart S (R, 32)
  /-- The place of the flag. -/
  flag : F = 0#64 ∨ Owned p.readable p.writable 1 (F, 1) ∧ H.Owned m F 1 ∧ Apart S (F, 1) ∧
    Apart (R, 32) (F, 1)

end BtcLean.Impl.ISA.RV64.Chain
