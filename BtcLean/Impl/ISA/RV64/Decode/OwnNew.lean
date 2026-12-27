import BtcLean.Impl.ISA.RV64.Decode.PoolMove

/-!
  # New objects of the transaction reader

  Checked claims:

  * `ArenaOwn.cons`: a new object joins the ranges of the function.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k : Nat}
  {ks W w l new : List (Word × Nat)} {m heap : Memory} {a : Word} {s : Arena}
  {q : Word × Nat}

/-- A new object joins the ranges of the function. -/
theorem ArenaOwn.cons (h : ArenaOwn G S A sp ks W heap a s)
    (now : Now G S A sp depth w l new k heap) (one : Covered [q] w) (two : Covered [q] l)
    (fresh : Fresh G m heap [] q) (away : Away q ks)
    (live : ∀ t ∈ s.open ++ (s.kept ++ W), ∀ x, Hits t x → G.heap.live m x) :
    ArenaOwn G S A sp ks (q :: W) heap a s := by
  have none {t : Word × Nat} (mem : t ∈ s.open ++ (s.kept ++ W)) : Apart t q :=
    fun x hit other => by
      obtain ⟨_, no, _⟩ := (fresh x other).2.2.2 (live t mem x hit)
      cases no
  have own := now.aside one two (List.forall_mem_singleton.mpr away)
  refine ⟨h.at_, h.chunks, (own.join h.pool).over fun t mem x hit => ⟨t, ?_, hit⟩, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto
  · have order : (q :: (s.open ++ (s.kept ++ W))).Perm (s.open ++ (s.kept ++ q :: W)) :=
      List.perm_middle.symm.trans (List.Perm.append_left _ List.perm_middle.symm)
    exact (order.pairwise_iff fun h => h.symm).mp
      (List.pairwise_cons.mpr ⟨fun t mem => (none mem).symm, h.pairs⟩)

end BtcLean.Impl.ISA.RV64.Decode
