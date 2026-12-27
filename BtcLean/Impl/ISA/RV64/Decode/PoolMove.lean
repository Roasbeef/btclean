import BtcLean.Impl.ISA.RV64.Decode.OwnMove

/-!
  # A pool between two calls

  Checked claims:

  * `Pool.unseen`: a value that the caller did not see meets no range of the pool.
  * `leads_hold`: the function keeps the pool while it writes its own ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k : Nat}
  {l l' hs w new : List (Word × Nat)} {m m' : Memory} {q : Word × Nat}

/-- A value that the caller did not see meets no range of the pool. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Go.Pool.unseen (h : Pool G S A sp l hs m')
    (far : Unseen G m q) (live : ∀ t ∈ hs, ∀ x, Hits t x → G.heap.live m x) :
    Pool G S A sp (q :: l) hs m' where
  able := h.able
  held := h.held
  mine := h.mine
  away t mem := List.forall_mem_cons.mpr
    ⟨fun x hit hit' => far x hit' (h.able t mem x hit).1 (live t mem x hit), h.away t mem⟩

/-- The function keeps the pool while it writes its own ranges. -/
theorem leads_hold {pc : Word} {u : Nat → Word} {heap : Memory}
    {post : BtcLean.Impl.Btcd.RiscV.State → Prop} (hold : Pool G S A sp l hs m)
    (now : Now G S A sp depth w l' new k m) (sub : Covered w l) (stores : Changes w m heap)
    (next : Pool G S A sp l hs heap → Now G S A sp depth w l' new k heap →
      (∀ q ∈ hs, Same q m heap) → Wide.Leads G.p G.lib ⟨pc, u, heap⟩ post) :
    Wide.Leads G.p G.lib ⟨pc, u, heap⟩ post :=
  next (hold.stores now.able stores) (now.stores stores) (hold.same sub stores)

end BtcLean.Impl.ISA.RV64.Decode
