import BtcLean.Impl.ISA.RV64.Decode.Staged

/-!
  # The plan of the copy loops

  Checked claims:

  * `CopyPlan.inside`: each slice is a part of the transaction.
  * `CopyPlan.room`: the next script fits into the new array.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- In the memory `M`, the slices `cells` are parts of the ranges `W`, and their bytes are in the
ranges `K`. The new array of `T` bytes at `Z` has room for all of them. -/
structure CopyPlan (G : Program) (W K : List (Word × Nat)) (M : Memory) (Z : Word) (T : Nat)
    (cells : List (Word × List UInt8)) : Prop where
  /-- The slices do not overlap. -/
  apart : cells.Pairwise fun a b => Apart (a.1, 24) (b.1, 24)
  /-- Their bytes are staged. -/
  staged : ∀ c ∈ cells, ∃ p, Staged G W K M c p
  /-- The size of the array. -/
  total : cellBytes cells = T
  /-- It is not large. -/
  small : T < 2 ^ 32
  /-- The program may write the array. -/
  array : Owned G.p.readable G.p.writable 1 (Z, T)

variable {G : Program} {W K : List (Word × Nat)} {M : Memory} {Z : Word} {T : Nat}
  {done todo cells : List (Word × List UInt8)} {c : Word × List UInt8}

/-- A staged slice is a part of the transaction. -/
theorem Staged.within {m : Memory} {p : Word} (h : Staged G W K m c p) :
    Inside [(c.1, 24)] W := fun q one x hit => by
  obtain ⟨d, N, o, mem, fit, -, addr⟩ := h.part
  obtain rfl := List.mem_singleton.mp one
  rw [addr] at hit
  exact ⟨_, mem, RV64.Chain.part_slice fit x hit⟩

/-- Each slice is a part of the transaction. -/
theorem CopyPlan.inside (h : CopyPlan G W K M Z T cells) (mem : c ∈ cells) :
    Inside [(c.1, 24)] W :=
  let ⟨_, staged⟩ := h.staged c mem
  staged.within

/-- The next script fits into the new array. -/
theorem CopyPlan.room (h : CopyPlan G W K M Z T (done ++ c :: todo)) :
    cellBytes done + c.2.length ≤ T := by
  have total := h.total
  simp only [cellBytes, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at total ⊢
  omega

end BtcLean.Impl.ISA.RV64.Decode
