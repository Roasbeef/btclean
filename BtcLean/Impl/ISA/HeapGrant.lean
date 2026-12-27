import BtcLean.Impl.ISA.Heap
import BtcLean.Impl.ISA.HeapUnits

/-!
  # The answer to a request for heap storage

  A grant says what a successful request may do. The allocator can write
  its own bytes and the new block. The stack below the call is listed
  separately, because those bytes are taken.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A request for `n` bytes returns the block at `a`. Only the ranges in
`rs` and bytes that were not taken can change. -/
structure Heap.Grant {ok : Word → Prop} (H : Heap ok) (rs : List (Word × Nat)) (m heap : Memory)
    (n : Nat) (a : Word) : Prop where
  /-- No byte of the block was in use. -/
  fresh : ∀ i < n, ¬ H.taken m (a + word i)
  /-- The address is aligned for every scalar and vector type. -/
  aligned : a.toNat % 16 = 0
  /-- The request did not fail. -/
  nonzero : a ≠ 0
  /-- The block does not wrap around the address space. -/
  fits : a.toNat + n < 2 ^ 64
  /-- Taken bytes outside the listed ranges keep their values. -/
  kept : ∀ x, H.taken m x → Outside rs x → heap x = m x
  /-- Taken bytes stay taken. -/
  taken : ∀ x, H.taken m x → H.taken heap x
  /-- The block is live. -/
  live : H.block heap a n
  /-- The other blocks stay live. -/
  blocks : ∀ b k, H.block m b k → H.block heap b k
  /-- The request uses up a part of the counted room, by its size. -/
  room : ∀ k, H.room m (k + units n) → H.room heap k

end BtcLean.Impl.ISA
