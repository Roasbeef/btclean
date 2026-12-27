import BtcLean.Impl.ISA.RV64.Chain.GrowHashes
import BtcLean.Impl.ISA.RV64.Chain.MerkleFrame.Row

/-!
  # The type `Level`

  This type belongs to `MerkleFrame.lean`:
  the state of Core's merkle computation on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- The vector holds the level `xs`. At the start it held `n` hashes in the
block at `b`, and the memory was `m`. -/
structure Level (p : Permissions) (H : Heap (Data p)) (v b : Word) (n cap : Nat) (r : Nat → Word)
    (m : Memory) (c : Word) (size : Nat) (xs : List Hash256) (heap : Memory) : Prop where
  /-- The vector. -/
  row : Row p H v c size xs heap
  /-- A byte of the block that was in use at the start belongs to the first
  block. -/
  from_ : ∀ x, Hits (c, 32 * size) x → H.taken m x → Hits (b, 32 * cap) x
  /-- The stack is in use. -/
  stack : H.Owned heap (r 2 - 4320#64) 4320
  /-- So is the object. -/
  vector : H.Owned heap v 24
  /-- Other bytes in use have their old values. -/
  keeps : H.Keeps [(v, 24), (b, 32 * cap), (r 2 - 4320#64, 4320)] m heap
  /-- Other blocks are live. -/
  blocks : ∀ a k, H.block m a k → a ≠ b → H.block heap a k
  /-- The function takes at most one block of twice the size. -/
  room : ∀ k, H.room m (k + units (64 * n)) → H.room heap k
  /-- An odd level has place for one more hash, or the vector has not grown yet. -/
  spare : xs.length % 2 = 1 → xs.length < size ∨
    xs.length = n ∧ c = b ∧ ∀ k, H.room m k → H.room heap k
  /-- There are not too many hashes. -/
  short : 32 * xs.length ≤ largeLimit
  /-- A vector without a block has not grown. -/
  same : size = 0 → c = b ∧ cap = 0

end BtcLean.Impl.ISA.RV64.Chain
