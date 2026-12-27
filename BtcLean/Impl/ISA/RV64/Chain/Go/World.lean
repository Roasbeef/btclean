import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # The state of the runtime between two calls

  Checked claims:
  * Writes to ranges without records and inputs keep the state.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- The inputs have their values, the whole stack is in use, and the runtime
can serve calls. -/
structure World (G : Program) (S : Given) (m : Memory) : Prop where
  /-- The inputs have their first values. -/
  still : Still S.I S.start m
  /-- The inputs are in use. -/
  live : ∀ x, S.I x → G.heap.live m x
  /-- No input is a record. -/
  plain : ∀ x, S.I x → ¬G.heap.records x
  /-- No input is on the stack. -/
  off : ∀ x, S.I x → x.toNat < G.heap.floor ∨ G.top ≤ x.toNat
  /-- The whole stack is in use. -/
  stack : ∀ x : Word, G.heap.floor ≤ x.toNat → x.toNat < G.top → G.heap.live m x
  /-- The bound of the stack can be read. -/
  guard : Shown G.p.readable 8 (G.thread + 16#64, 8)
  /-- The bound of the stack is an input. -/
  guard_in : Within S.I (G.thread + 16#64, 8)
  /-- The records are in order. -/
  tidy : G.tidy m

variable {G : Program} {S : Given} {m m' : Memory} {w : List (Word × Nat)} {x : Word}

/-- Writes to such ranges keep all records. -/
theorem records_same (able : ∀ r ∈ w, Able G S r) (stores : Changes w m m')
    (mine : G.heap.records x) : m' x = m x :=
  stores x (outside_iff.mpr fun r mem hit => (able r mem x hit).2.1 mine)

/-- They keep the ranges in use. -/
theorem live_same (able : ∀ r ∈ w, Able G S r) (stores : Changes w m m') :
    G.heap.live m' = G.heap.live m :=
  (G.heap.view m m' fun _ => records_same able stores).1

/-- They keep the room of the heap. -/
theorem room_same (able : ∀ r ∈ w, Able G S r) (stores : Changes w m m') :
    G.heap.room m' = G.heap.room m :=
  (G.heap.view m m' fun _ => records_same able stores).2

/-- They keep the state. -/
theorem World.stores (h : World G S m) (able : ∀ r ∈ w, Able G S r) (stores : Changes w m m') :
    World G S m' where
  still x own := (stores x (outside_iff.mpr fun r mem hit => (able r mem x hit).2.2 own)).trans
    (h.still x own)
  live x own := by rw [live_same able stores]; exact h.live x own
  plain := h.plain
  off := h.off
  stack x low high := by rw [live_same able stores]; exact h.stack x low high
  guard := h.guard
  guard_in := h.guard_in
  tidy := G.tidy_view m m' (fun _ => records_same able stores) h.tidy

end BtcLean.Impl.ISA.RV64.Go
