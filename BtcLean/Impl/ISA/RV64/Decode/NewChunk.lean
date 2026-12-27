import BtcLean.Impl.ISA.RV64.Decode.ChunkAt

/-!
  # A chunk that a pool has returned

  The pool hands out a chunk that nobody else uses. Its bytes can have any
  values.

  Checked claims:

  * `fresh_across`: a range that is new in a middle part of a run is new in the whole run.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The chunk was not in use in `m`. In `heap` the program owns it. -/
structure NewChunk (G : Program) (m heap : Memory) (c : Chunk) (i : Nat) : Prop where
  /-- It is a chunk of the class `i`. -/
  at_ : ChunkAt G heap c i
  /-- The header is new. -/
  box : Fresh G m heap [] (c.box, 24)
  /-- The array is new. -/
  data : Fresh G m heap [] (c.data, c.size)
  /-- They do not meet. -/
  apart : Apart (c.box, 24) (c.data, c.size)

/-- A range that is new in a middle part of a run is new in the whole run. -/
theorem fresh_across {G : Program} {m₀ m heap heap' : Memory} {old : List (Word × Nat)}
    {s : Word × Nat} (h : Fresh G m heap old s) (first : ∀ x, G.heap.live m₀ x → G.heap.live m x)
    (last : ∀ x, Hits s x → G.heap.live heap x → G.heap.live heap' x) : Fresh G m₀ heap' old s :=
  fun x hit => ⟨(h x hit).1, (h x hit).2.1, last x hit (h x hit).2.2.1,
    fun use => (h x hit).2.2.2 (first x use)⟩

/-- A range without bytes is new. -/
theorem fresh_none {G : Program} {m heap : Memory} {old : List (Word × Nat)} (a : Word) :
    Fresh G m heap old (a, 0) := fun _ hit => (Nat.not_lt_zero _ hit).elim

end BtcLean.Impl.ISA.RV64.Decode
