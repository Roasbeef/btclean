import BtcLean.Impl.ISA.RV64.Decode.ArenaOwn

/-!
  # Ranges that a loop uses for one step

  A loop over an array writes one element in each step. The element leaves the
  pool, and it goes back at the end of the step.

  Checked claims:

  * `ArenaOwn.over`: the pool only depends on the addresses of the other ranges.
  * `ArenaOwn.take`, `ArenaOwn.put`: a range leaves the pool or goes back.
  * `ArenaOwn.keep`: a call keeps the script buffer if it keeps the pool.
  * `leads_own`: a function can use the script buffer in its next call.
  * `pairs_cut`, `cut_points`, `points_cut`: an array and one of its elements.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- Each address of the first list is in the second one. -/
def Inside (V W : List (Word × Nat)) : Prop := ∀ q ∈ V, ∀ x, Hits q x → ∃ u ∈ W, Hits u x

variable {G : Program} {S : Given} {A : Activation} {sp : Word}
  {depth k : Nat} {ks T V W L new : List (Word × Nat)} {m : Memory} {a d : Word} {s : Arena}
  {o j n : Nat}

/-- The pool only depends on the addresses of the other ranges. -/
theorem ArenaOwn.over (h : ArenaOwn G S A sp ks W m a s) (sub : Inside V W)
    (pairs : V.Pairwise Apart) : ArenaOwn G S A sp ks V m a s where
  at_ := h.at_
  chunks := h.chunks
  pool := h.pool.over fun q mem x hit => by
    rw [← List.append_assoc] at mem ⊢
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨q, List.mem_append_left _ mem, hit⟩
    · obtain ⟨u, one, two⟩ := sub q mem x hit
      exact ⟨u, List.mem_append_right _ one, two⟩
  pairs := by
    have all := h.pairs
    rw [← List.append_assoc] at all ⊢
    obtain ⟨one, _, three⟩ := List.pairwise_append.mp all
    refine List.pairwise_append.mpr ⟨one, pairs, fun q mem u at_ x hit other => ?_⟩
    obtain ⟨v, first, last⟩ := sub u at_ x other
    exact three q mem v first x hit last

/-- The order of the other ranges is not important. -/
theorem ArenaOwn.perm (h : ArenaOwn G S A sp ks W m a s) (same : W.Perm V) :
    ArenaOwn G S A sp ks V m a s :=
  h.over (fun q mem _ hit => ⟨q, same.mem_iff.mpr mem, hit⟩)
    ((same.pairwise_iff fun h => h.symm).mp
      (List.pairwise_append.mp (List.pairwise_append.mp h.pairs).2.1).2.1)

/-- Some ranges leave the pool. -/
theorem ArenaOwn.take (h : ArenaOwn G S A sp ks (T ++ W) m a s)
    (now : Now G S A sp depth ks ks new k m) :
    Now G S A sp depth (ks ++ T) (ks ++ T) new k m ∧ ArenaOwn G S A sp (ks ++ T) W m a s := by
  have all := h.pairs
  rw [← List.append_assoc] at all
  obtain ⟨one, two, three⟩ := List.pairwise_append.mp all
  obtain ⟨four, five, six⟩ := List.pairwise_append.mp two
  have pool := h.pool
  rw [← List.append_assoc] at pool
  have parts := pool.split
  refine ⟨now.with_pool parts.2.split.1, h.at_, h.chunks, ?_, ?_⟩
  · refine ((parts.1.join parts.2.split.2).more (qs := T) fun q mem u at_ => ?_).over
      fun q mem x hit => ⟨q, by rwa [List.append_assoc], hit⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact three q mem u (List.mem_append_left _ at_)
    · exact (six u at_ q mem).symm
  · rw [← List.append_assoc]
    exact List.pairwise_append.mpr ⟨one, five, fun q mem u at_ =>
      three q mem u (List.mem_append_right _ at_)⟩

/-- They do not meet each other or the ranges of the function. -/
theorem ArenaOwn.parts (h : ArenaOwn G S A sp ks (T ++ W) m a s) :
    T.Pairwise Apart ∧ ∀ q ∈ T, Away q ks := by
  have all := h.pairs
  rw [← List.append_assoc] at all
  refine ⟨(List.pairwise_append.mp (List.pairwise_append.mp all).2.1).1, fun q mem =>
    h.pool.away q ?_⟩
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ mem))

/-- They go back. -/
theorem ArenaOwn.put (h : ArenaOwn G S A sp (ks ++ T) W m a s)
    (now : Now G S A sp depth (ks ++ T) (ks ++ T) new k m)
    (parts : T.Pairwise Apart ∧ ∀ q ∈ T, Away q ks) :
    Now G S A sp depth ks ks new k m ∧ ArenaOwn G S A sp ks (T ++ W) m a s := by
  have left : Covered ks (ks ++ T) := fun q mem => ⟨q, List.mem_append_left _ mem, fun _ => id⟩
  have right : Covered T (ks ++ T) := fun q mem => ⟨q, List.mem_append_right _ mem, fun _ => id⟩
  have pool := h.pool.split
  have far {q : Word × Nat} (mem : q ∈ s.open ++ (s.kept ++ W)) : Away q T := fun u at_ =>
    h.pool.away q mem u (List.mem_append_right _ at_)
  obtain ⟨one, two, three⟩ := List.pairwise_append.mp h.pairs
  obtain ⟨four, five, six⟩ := List.pairwise_append.mp two
  refine ⟨now.less left left (fun q mem => ⟨q, mem, fun _ => id⟩) le_rfl le_rfl, h.at_, h.chunks,
    ((h.pool.less left).join (now.aside right right parts.2)).over fun q mem x hit =>
      ⟨q, ?_, hit⟩, ?_⟩
  · simp only [List.mem_append] at mem ⊢
    tauto
  · refine List.pairwise_append.mpr ⟨one, List.pairwise_append.mpr ⟨four,
      List.pairwise_append.mpr ⟨parts.1, five, fun q mem u at_ => ?_⟩, fun q mem u at_ => ?_⟩,
        fun q mem u at_ => ?_⟩
    · exact (far (List.mem_append_right _ (List.mem_append_right _ at_)) q mem).symm
    · exact (List.mem_append.mp at_).elim (far (List.mem_append_right _
        (List.mem_append_left _ mem)) u) (six q mem u)
    · rcases List.mem_append.mp at_ with at_ | at_
      · exact three q mem u (List.mem_append_left _ at_)
      · exact (List.mem_append.mp at_).elim (far (List.mem_append_left _ mem) u)
          fun at_ => three q mem u (List.mem_append_right _ at_)

/-- A call that keeps the pool keeps the script buffer. -/
theorem ArenaOwn.keep {heap : Memory} (h : ArenaOwn G S A sp ks W m a s)
    (pool : Pool G S A sp ks (s.open ++ (s.kept ++ W)) heap)
    (same : ∀ q ∈ s.open ++ (s.kept ++ W), Same q m heap) (self : Same (a, 72) m heap) :
    ArenaOwn G S A sp ks W heap a s where
  at_ := h.at_.same self (same _ (.head _))
  chunks c mem := by
    obtain ⟨i, chunk⟩ := h.chunks c mem
    exact ⟨i, chunk.same (same _ (List.mem_append_right _ (List.mem_append_left _
      (box_kept mem))))⟩
  pool := pool
  pairs := h.pairs

/-- The function uses the script buffer in its next call. The call starts behind some
stores. -/
theorem leads_own {pc : Word} {q : Nat → Word} {heap : Memory}
    {post : BtcLean.Impl.Btcd.RiscV.State → Prop} (h : ArenaOwn G S A sp ks W m a s)
    (now : Now G S A sp depth ks ks new k m) (stores : Changes ks m heap)
    (self : Same (a, 72) m heap)
    (next : ArenaOwn G S A sp ks W heap a s →
      Now G S A sp depth (ks ++ s.open) (ks ++ s.open) new k heap →
      Pool G S A sp (ks ++ s.open) (s.kept ++ W) heap →
      (∀ q ∈ s.kept ++ W, Same q m heap) → Wide.Leads G.p G.lib ⟨pc, q, heap⟩ post) :
    Wide.Leads G.p G.lib ⟨pc, q, heap⟩ post :=
  have own := h.stores now stores self
  next own (own.now (now.stores stores)) own.rest fun q mem =>
    h.pool.same (fun q mem => ⟨q, mem, fun _ => id⟩) stores q (List.mem_append_right _ mem)

/-- An array is one element, the elements in front of it and those behind it. -/
def cutRanges (d : Word) (n o j : Nat) : List (Word × Nat) :=
  [(d + BitVec.ofNat 64 o, j), (d, o), (d + BitVec.ofNat 64 (o + j), n - (o + j))]

/-- They do not meet. -/
theorem pairs_cut (h : ((d, n) :: L).Pairwise Apart) (le : o + j ≤ n) (small : n < 2 ^ 63) :
    (cutRanges d n o j ++ L).Pairwise Apart := by
  obtain ⟨one, two⟩ := List.pairwise_cons.mp h
  refine List.pairwise_append.mpr ⟨?_, two, fun q mem u at_ x hit => one u at_ x ?_⟩
  · unfold cutRanges
    simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, List.Pairwise.nil]
    refine ⟨⟨fun x hit other => ?_, fun x hit other => ?_⟩, fun x hit other => ?_⟩ <;>
    · unfold Hits at *
      dsimp only at *
      bv_omega
  · unfold cutRanges at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    unfold Hits at *
    dsimp only at *
    rcases mem with rfl | rfl | rfl <;> dsimp only at hit <;> bv_omega

/-- The parts have no other addresses. -/
theorem cut_points (le : o + j ≤ n) :
    Inside (cutRanges d n o j ++ L) ((d, n) :: L) := by
  intro q mem x hit
  rcases List.mem_append.mp mem with mem | mem
  · refine ⟨_, .head _, ?_⟩
    unfold cutRanges at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    unfold Hits at *
    dsimp only at *
    rcases mem with rfl | rfl | rfl <;> dsimp only at hit <;> bv_omega
  · exact ⟨q, .tail _ mem, hit⟩

/-- And they have all addresses. -/
theorem points_cut (le : o + j ≤ n) :
    Inside ((d, n) :: L) (cutRanges d n o j ++ L) := by
  intro q mem x hit
  rcases List.mem_cons.mp mem with rfl | mem
  · by_cases one : (x - d).toNat < o
    · exact ⟨(d, o), by simp [cutRanges], one⟩
    by_cases two : (x - d).toNat < o + j
    · refine ⟨(d + BitVec.ofNat 64 o, j), by simp [cutRanges], ?_⟩
      unfold Hits at *
      dsimp only at *
      bv_omega
    · refine ⟨(d + BitVec.ofNat 64 (o + j), n - (o + j)), by simp [cutRanges], ?_⟩
      unfold Hits at *
      dsimp only at *
      bv_omega
  · exact ⟨q, List.mem_append_right _ mem, hit⟩

end BtcLean.Impl.ISA.RV64.Decode
