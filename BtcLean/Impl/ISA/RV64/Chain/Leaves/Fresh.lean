import BtcLean.Impl.ISA.RV64.Chain.MerkleStore

/-!
  # The type `Fresh`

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

/-- The function holds a new block for `n` hashes at `c`, or no block for no
hashes. It has changed nothing else but its stack `S`. -/
structure Fresh (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (c : Word) (n : Nat)
    (m heap : Memory) : Prop where
  /-- The function may use the block. -/
  own : Owned p.readable p.writable 16 (c, 32 * n)
  /-- It does not wrap around the address space. -/
  wrap : c.toNat + 32 * n < 2 ^ 64
  /-- It is live. -/
  live : 0 < n → c ≠ 0#64 ∧ H.block heap c (32 * n)
  /-- Without hashes there is no block. -/
  null : n = 0 → c = 0#64
  /-- The block was not in use at the start. -/
  free : ∀ x, Hits (c, 32 * n) x → ¬H.taken m x
  /-- The stack is in use. -/
  stack : H.Owned heap S.1 S.2
  /-- The other bytes in use have their old values. -/
  keeps : H.Keeps [S] m heap
  /-- The other blocks are live. -/
  blocks : ∀ a k, H.block m a k → H.block heap a k
  /-- The block takes its part of the room. -/
  room : ∀ k, H.room m (k + units (32 * n)) → H.room heap k

end BtcLean.Impl.ISA.RV64.Chain
