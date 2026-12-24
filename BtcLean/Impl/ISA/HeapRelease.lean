import BtcLean.Impl.ISA.Heap

/-!
  # The answer to returning a heap block

  The released bytes belong to the allocator again, which may overwrite
  them at once. The program can no longer rely on them.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The block of `n` bytes at `a` is returned. Only the ranges in `rs`,
that block and bytes that were not taken can change. -/
structure Heap.Release {ok : Word → Prop} (H : Heap ok) (rs : List (Word × Nat))
    (m heap : Memory) (a : Word) (n : Nat) : Prop where
  /-- Taken bytes outside the listed ranges and the block keep their values. -/
  kept : ∀ x, H.taken m x → Outside ((a, n) :: rs) x → heap x = m x
  /-- Taken bytes outside the block stay taken. -/
  taken : ∀ x, H.taken m x → n ≤ (x - a).toNat → H.taken heap x
  /-- The other blocks stay live. -/
  blocks : ∀ b k, H.block m b k → b ≠ a → H.block heap b k
  /-- No remaining request is lost. -/
  room : ∀ k, H.room m k → H.room heap k

end BtcLean.Impl.ISA
