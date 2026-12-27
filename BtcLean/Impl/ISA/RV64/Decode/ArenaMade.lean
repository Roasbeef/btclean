import BtcLean.Impl.ISA.RV64.Decode.OwnMove

/-!
  # The script buffer that a function returns

  Checked claims:

  * `Pool.fresh_from`: a pool is new for the caller, except for the ranges that it
    gave to the function.
  * `ArenaOwn.made`: the same for the script buffer and the other ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The function returns the script buffer `t` at `a` and the ranges `N`. They are
new or come from the ranges `old`. -/
structure ArenaMade (G : Program) (m heap : Memory) (a : Word) (old N : List (Word × Nat))
    (t : Arena) : Prop where
  /-- The structure. -/
  at_ : ArenaAt G heap a t
  /-- The chunks have their classes. -/
  chunks : ∀ c ∈ t.chunks, ∃ i, ChunkAt G heap c i
  /-- The ranges do not meet. -/
  pairs : (t.open ++ (t.kept ++ N)).Pairwise Apart
  /-- The caller does not rely on them. -/
  fresh : ∀ q ∈ t.open ++ (t.kept ++ N), Fresh G m heap old q

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k : Nat}
  {ks W hs l L w old new : List (Word × Nat)} {heap : Memory} {a : Word} {t : Arena}

/-- A pool is new for the caller, except for the ranges that it gave to the function. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Go.Pool.fresh_from (h : Pool G S A sp l hs heap)
    (now : Now G S A sp depth w L new k heap)
    (stack : ∀ x : Word, sp.toNat ≤ x.toNat → x.toNat < A.base.toNat → ∃ q ∈ l, Hits q x)
    (sub : Inside A.writes (l ++ old)) : ∀ q ∈ hs, Fresh G A.mem heap old q := by
  intro q mem x hit
  have held := h.held q mem x hit
  refine ⟨(h.able q mem x hit).1, held.user, held.live, fun live => ?_⟩
  have high : x.toNat < G.heap.floor ∨ A.base.toNat ≤ x.toNat := by
    refine held.high.imp id fun above => ?_
    by_contra below
    obtain ⟨u, at_, other⟩ := stack x above (by omega)
    exact h.away q mem u at_ x hit other
  have wrote := h.mine q mem x hit ⟨live, held.user, high⟩
  rw [outside_iff] at wrote
  push_neg at wrote
  obtain ⟨u, one, two⟩ := wrote
  obtain ⟨v, three, four⟩ := sub u one x two
  rcases List.mem_append.mp three with three | three
  · exact absurd four (h.away q mem v three x hit)
  · exact ⟨v, three, four⟩

/-- The script buffer and the other ranges are new for the caller, except for the
ranges that it gave to the function. -/
theorem ArenaOwn.made (h : ArenaOwn G S A sp ks W heap a t)
    (now : Now G S A sp depth w l new k heap)
    (stack : ∀ x : Word, sp.toNat ≤ x.toNat → x.toNat < A.base.toNat → ∃ q ∈ ks, Hits q x)
    (sub : Inside A.writes (ks ++ old)) : ArenaMade G A.mem heap a old W t :=
  ⟨h.at_, h.chunks, h.pairs, h.pool.fresh_from now stack sub⟩

end BtcLean.Impl.ISA.RV64.Decode
