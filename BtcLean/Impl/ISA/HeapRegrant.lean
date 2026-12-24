import BtcLean.Impl.ISA.Heap

/-!
  # The answer to resizing a heap block

  Growing a block may move it. The old bytes are copied to the start of
  the new block, and the old address must not be used again.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The block of `k` bytes at `b` becomes a block of `n` bytes at `a`.
The two may overlap. -/
structure Heap.Regrant {ok : Word → Prop} (H : Heap ok) (rs : List (Word × Nat))
    (m heap : Memory) (b : Word) (k n : Nat) (a : Word) : Prop where
  /-- Every byte of the new block was free or belonged to the old one. -/
  fresh : ∀ i < n, H.taken m (a + word i) → (a + word i - b).toNat < k
  /-- The address is aligned for every scalar and vector type. -/
  aligned : a.toNat % 16 = 0
  /-- The request did not fail. -/
  nonzero : a ≠ 0
  /-- The block does not wrap around the address space. -/
  fits : a.toNat + n < 2 ^ 64
  /-- The common prefix is copied. -/
  copied : ∀ i, i < k → i < n → heap (a + word i) = m (b + word i)
  /-- Taken bytes outside the listed ranges and the old block keep their values. -/
  kept : ∀ x, H.taken m x → Outside ((b, k) :: rs) x → heap x = m x
  /-- Taken bytes outside the old block stay taken. -/
  taken : ∀ x, H.taken m x → k ≤ (x - b).toNat → H.taken heap x
  /-- The new block is live. -/
  live : H.block heap a n
  /-- The other blocks stay live. -/
  blocks : ∀ c j, H.block m c j → c ≠ b → H.block heap c j
  /-- The request uses up one of the remaining requests. -/
  room : ∀ j, H.room m (j + 1) → H.room heap j

end BtcLean.Impl.ISA
