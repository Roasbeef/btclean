import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.HashPairs
import BtcLean.Impl.ISA.RV64.Chain.RowWords

/-!
  # The type `Grown`

  This type belongs to `GrowHashes.lean`:
  appending to a full row of hashes in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell v b c a : Word} {n cap : Nat}
  {m mid start heap out : Memory} {r u : Nat → Word}

/-- The function holds the new block at `c` and has changed nothing else but
its stack. -/
structure Grown (H : Heap (Data p)) (c : Word) (n : Nat) (r : Nat → Word) (m heap : Memory) :
    Prop where
  /-- The function may use the block. -/
  own : Owned p.readable p.writable 16 (c, 64 * n)
  /-- It does not wrap around the address space. -/
  wrap : c.toNat + 64 * n < 2 ^ 64
  /-- It is a block. -/
  nonzero : c ≠ 0#64
  /-- The block is live. -/
  live : H.block heap c (64 * n)
  /-- It was not in use at the start. -/
  free : ∀ x, Hits (c, 64 * n) x → ¬H.taken m x
  /-- The stack is in use. -/
  stack : H.Owned heap (r 2 - 4208#64) 4208
  /-- The other bytes in use have their old values. -/
  keeps : H.Keeps [(r 2 - 4208#64, 4208)] m heap
  /-- The other blocks are live. -/
  blocks : ∀ a k, H.block m a k → H.block heap a k
  /-- The block takes its part of the room. -/
  room : ∀ k, H.room m (k + units (64 * n)) → H.room heap k

end BtcLean.Impl.ISA.RV64.Chain
