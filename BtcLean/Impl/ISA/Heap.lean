import BtcLean.Impl.ISA.Changes

/-!
  # The heap as its callers see it

  A signing routine keeps the script code, a signature push and a
  signature body in heap storage while its own caller owns other blocks.
  The routine needs to know only that a new block is not in use.

  A byte is taken if the program may rely on its value. The stack, the
  code and every live block consist of taken bytes. All other bytes
  belong to the allocator, including its own records. Which bytes are
  taken is a function of memory, and only the allocator's bytes can
  change the answer. This lets a contract speak about a single state.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An allocator whose free bytes all satisfy `ok`. -/
structure Heap (ok : Word → Prop) where
  /-- The program may rely on the value of this byte. -/
  taken : Memory → Word → Prop
  /-- A live block at this address with this size. -/
  block : Memory → Word → Nat → Prop
  /-- At least this many further requests succeed. A large request counts as
  several, as in `units`. -/
  room : Memory → Nat → Prop
  /-- A number of requests includes every smaller number. -/
  room_less : ∀ m k, room m (k + 1) → room m k
  /-- The program can use every byte that a request may return. -/
  usable : ∀ m x, ¬ taken m x → ok x
  /-- The program can use every byte of a live block. -/
  lent : ∀ m a n, block m a n → ∀ i < n, ok (a + word i)
  /-- Every byte of a live block is taken. -/
  inside : ∀ m a n, block m a n → ∀ i < n, taken m (a + word i)
  /-- Writes to taken bytes do not change which bytes are taken. -/
  taken_eq : ∀ m heap, (∀ x, ¬ taken m x → heap x = m x) → taken heap = taken m
  /-- Nor do they change the live blocks. -/
  block_eq : ∀ m heap, (∀ x, ¬ taken m x → heap x = m x) → block heap = block m
  /-- Nor do they change the number of further requests. -/
  room_eq : ∀ m heap, (∀ x, ¬ taken m x → heap x = m x) → room heap = room m

end BtcLean.Impl.ISA
