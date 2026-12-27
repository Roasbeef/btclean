import BtcLean.Impl.ISA.RV64.Parse.MadeRows

/-!
  # The block of a growing vector on RV64

  Checked claims:
  * `RowBlock.since`: the block stays in use.
  * `RowBlock.empty`: a vector that never had a record has no block.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Chain Wide

/-- The block of `n` bytes at `d`. The function that started in the memory `m`
requested it. -/
structure RowBlock {p : Permissions} (H : Heap (Data p)) (m : Memory) (d : Word) (n : Nat)
    (heap : Memory) : Prop where
  /-- The program may use the block. -/
  owned : Owned p.readable p.writable 8 (d, n)
  /-- It is in use. -/
  taken : H.Owned heap d n
  /-- It was not in use at the start. -/
  fresh : Unused H m (d, n)
  /-- It is in the lower half of the addresses. -/
  low : d.toNat + n < 2 ^ 63
  /-- It is a block of the allocator, or there is none. -/
  live : n = 0 ∧ d = 0#64 ∨ 0 < n ∧ H.block heap d n ∧ d ≠ 0#64

/-- What a new record must avoid: the bytes that the caller uses and the block. -/
def Far {p : Permissions} (H : Heap (Data p)) (m : Memory) (d : Word) (n : Nat) (y : Word) : Prop :=
  H.taken m y ∨ Hits (d, n) y

variable {p : Permissions} {H : Heap (Data p)} {m heap out : Memory} {d : Word} {n c : Nat}
  {S : List (Word × Nat)}

/-- The block stays in use. -/
theorem RowBlock.since (h : RowBlock H m d n heap) (step : Since H [] S c heap out) :
    RowBlock H m d n out :=
  { h with
    taken := step.owned h.taken
    live := h.live.imp_right fun live =>
      ⟨live.1, step.blocks d n live.1 live.2.2 live.2.1 (by simp), live.2.2⟩ }

/-- No block. -/
theorem RowBlock.empty : RowBlock H m 0#64 0 heap :=
  ⟨⟨⟨rfl, by simp, fun _ no => absurd no (Nat.not_lt_zero _)⟩, by simp,
      fun _ no => absurd no (Nat.not_lt_zero _)⟩, fun _ no => absurd no (Nat.not_lt_zero _),
    fun _ no => absurd no (Nat.not_lt_zero _), by decide, .inl ⟨rfl, rfl⟩⟩

/-- The block is apart from everything that the caller uses. -/
theorem RowBlock.apart (h : RowBlock H m d n heap) {a : Word} {k : Nat} (own : H.Owned m a k) :
    Apart (d, n) (a, k) := h.fresh.apart own

end BtcLean.Impl.ISA.RV64.Parse
