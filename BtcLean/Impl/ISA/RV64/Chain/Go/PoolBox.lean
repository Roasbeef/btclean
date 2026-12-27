import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # Small values for an interface in a run with a pool

  The runtime stores small numbers for an interface in a table of its own or in a new object.
  In both cases the value meets nothing that the function owns.

  Checked claims:
  * `Pool.cons_unseen`: the value meets no range of the pool.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {l qs hs w : List (Word × Nat)}
  {m m₁ m' : Memory} {s : Word × Nat}

/-- The value at `s` was not in use in front of the call, except in a part of the memory that no
function writes. The function has written to its own ranges before. -/
theorem Pool.cons_unseen (h : Pool G S A sp l hs m') (was : Pool G S A sp qs hs m)
    (able : ∀ r ∈ w, Able G S r) (stores : Changes w m m₁) (unseen : Unseen G m₁ s) :
    Pool G S A sp (s :: l) hs m' where
  able := h.able
  held := h.held
  mine := h.mine
  away t mem := List.forall_mem_cons.mpr ⟨fun x hit hit' => unseen x hit' (h.able t mem x hit).1
    (by rw [live_same able stores]; exact was.live t mem x hit), h.away t mem⟩

end BtcLean.Impl.ISA.RV64.Go
