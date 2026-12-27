import BtcLean.Impl.ISA.RV64.Chain.Go.Inner
import BtcLean.Impl.ISA.RV64.Chain.HoldRun

/-!
  # Calls inside a reorganization

  btcd's reorganizeChain calls verifyReorganizationValidity, and connectBestChain calls
  reorganizeChain. The callee works on the same storage as its caller. These rules describe
  the callee as a part of the run of its caller.

  Checked claims:
  * `HoldRun.perm`: the order of the ranges does not matter.
  * `HoldRun.cover`: the function can split its ranges.
  * `HoldRun.enter`: a callee has its own frame. It leaves the other ranges of the caller
    alone.
  * `HoldState.leave`, `HoldRun.leave`: behind the return, the caller owns the new objects of the
    callee.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The fixed values of a callee with the stack pointer `sp`. It leaves the ranges `b` of its
caller alone. -/
abbrev HoldSite.inner (H : HoldSite) (sp : Word) (b : List (Word × Nat)) (m : Memory) : HoldSite :=
  { H with sp := sp, kept := b ++ H.kept, base := m }

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {a b f f' g n n' : List (Word × Nat)} {s s' : BestStore} {t t' : Word}
  {l l' : List BlockHeader} {W W' : Word → Word} {c c' : CoinState} {depth d e e' k : Nat}
  {q q' q'' : Nat → Word} {m m' : Memory} {sp : Word}

/-- A range that meets no range of `f` meets no part of them. -/
private theorem away_parts {r : Word × Nat} (away : Away r f) (sub : Covered a f) : Away r a :=
  fun u mem x hit other => by
    obtain ⟨w, one, part⟩ := sub u mem
    exact away w one x hit (part x other)

/-- Two ranges do not meet, in the other order. -/
private theorem apart_swap {r u : Word × Nat} (h : Apart r u) : Apart u r :=
  fun x hit other => h x other hit

/-- The order of the ranges does not matter. -/
theorem HoldRun.perm (run : HoldRun G V C S H f n s t l W c depth e q m) (perm : f'.Perm f) :
    HoldRun G V C S H f' n s t l W c depth e q m := by
  have wide : (holdRanges H.i H.v f').Perm (holdRanges H.i H.v f) :=
    ((perm.cons _).cons _).cons _
  have mem {r : Word × Nat} (one : r ∈ holdRanges H.i H.v f' ++ H.kept) :
      r ∈ holdRanges H.i H.v f ++ H.kept := (wide.append_right _).subset one
  exact ⟨⟨run.now.less (fun r one => ⟨r, wide.subset one, .refl⟩) (fun r one => ⟨r, mem one, .refl⟩)
    (fun r one => ⟨r, one, .refl⟩) le_rfl le_rfl, run.pool.less fun r one => ⟨r, mem one, .refl⟩,
      run.fresh, run.site, run.off, run.apart.perm wide.symm fun h => h.symm,
      fun r one u at_ => run.clear r one u (wide.subset at_), run.quiet, run.top, run.thread,
      run.index⟩, run.coins⟩

/-- The function can replace its ranges by parts of them. -/
theorem HoldRun.cover (run : HoldRun G V C S H f n s t l W c depth e q m) (sub : Covered f' f)
    (apart : f'.Pairwise Apart) : HoldRun G V C S H f' n s t l W c depth e q m := by
  have whole : Covered (holdRanges H.i H.v f') (holdRanges H.i H.v f) := fun r mem => by
    rcases mem_ranges.mp mem with mem | mem
    · exact ⟨r, mem_ranges.mpr (.inl mem), .refl⟩
    · obtain ⟨u, one, part⟩ := sub r mem
      exact ⟨u, mem_ranges.mpr (.inr one), part⟩
  have wide : Covered (holdRanges H.i H.v f' ++ H.kept) (holdRanges H.i H.v f ++ H.kept) :=
    fun r mem => by
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨u, one, part⟩ := whole r mem
        exact ⟨u, List.mem_append_left _ one, part⟩
      · exact ⟨r, List.mem_append_right _ mem, .refl⟩
  obtain ⟨one, two, three, -⟩ := run.fixed sub
  have a₁ := List.pairwise_cons.mp run.apart
  have a₂ := List.pairwise_cons.mp a₁.2
  refine ⟨⟨run.now.less whole wide (fun r mem => ⟨r, mem, .refl⟩) le_rfl le_rfl,
    run.pool.less wide, run.fresh, run.site, run.off, ?_, fun r mem =>
      away_parts (run.clear r mem) whole, run.quiet, run.top, run.thread, run.index⟩, run.coins⟩
  exact List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨a₁.1 _ (.head _),
    List.forall_mem_cons.mpr ⟨a₁.1 _ (.tail _ (.head _)), one⟩⟩, List.pairwise_cons.mpr
      ⟨List.forall_mem_cons.mpr ⟨a₂.1 _ (.head _), two⟩, List.pairwise_cons.mpr ⟨three, apart⟩⟩⟩

/-- The callee can write its frame of `k` bytes and the ranges `a` of its caller. -/
theorem HoldRun.enter (run : HoldRun G V C S H f n s t l W c depth e q m)
    (at_ : sp = H.sp - BitVec.ofNat 64 k) (split : d + k ≤ depth) (even : k % 8 = 0)
    (use : Covered a f) (apart : a.Pairwise Apart) (leave : Covered b f)
    (far : ∀ r ∈ b, Away r a) (top : q' 2 = sp) (thread : q' 27 = G.thread) :
    HoldRun G V C S (H.inner sp b m) ((sp, k) :: a) n s t l W c d e q' m := by
  subst at_
  have fit : k ≤ depth := by omega
  have beside {r : Word × Nat} (held : Held G H.sp m r) := frame_beside run.now.stack fit held
  have whole : Covered (holdRanges H.i H.v a) (holdRanges H.i H.v f) := fun r mem => by
    rcases mem_ranges.mp mem with mem | mem
    · exact ⟨r, mem_ranges.mpr (.inl mem), .refl⟩
    · obtain ⟨u, one, part⟩ := use r mem
      exact ⟨u, mem_ranges.mpr (.inr one), part⟩
  have wide : Covered (b ++ H.kept) (holdRanges H.i H.v f ++ H.kept) := fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨u, one, part⟩ := leave r mem
      exact ⟨u, List.mem_append_left _ (mem_ranges.mpr (.inr one)), part⟩
    · exact ⟨r, List.mem_append_right _ mem, .refl⟩
  obtain ⟨one, two, three, others⟩ := run.fixed use
  obtain ⟨one', two', three', others'⟩ := run.fixed leave
  have p₁ := List.pairwise_cons.mp run.apart
  have p₂ := List.pairwise_cons.mp p₁.2
  have fixed : ∀ r ∈ holdRanges H.i H.v [], Held G H.sp m r := fun r mem =>
    run.now.held r (List.mem_append_left _ (mem_ranges.mpr (.inl mem)))
  have own : ∀ r ∈ a, Held G H.sp m r := fun r mem => by
    obtain ⟨u, at_, part⟩ := use r mem
    exact (run.now.held u (List.mem_append_left _ (mem_ranges.mpr (.inr at_)))).part part
  have rest : ∀ r ∈ b ++ H.kept, Held G H.sp m r := fun r mem => by
    obtain ⟨u, at_, part⟩ := wide r mem
    exact (run.now.held u at_).part part
  have near {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v ((H.sp - BitVec.ofNat 64 k, k) :: a)) :
      r = (H.sp - BitVec.ofNat 64 k, k) ∨ r ∈ holdRanges H.i H.v a := by
    rcases mem_ranges.mp mem with mem | mem
    · exact .inr (mem_ranges.mpr (.inl mem))
    · exact (List.mem_cons.mp mem).imp_right fun mem => mem_ranges.mpr (.inr mem)
  refine ⟨⟨(run.now.lower split even).less (fun r mem => ?_) (fun r mem => ?_)
    (fun r mem => ⟨r, mem, .refl⟩) le_rfl le_rfl, ⟨run.pool.able, fun r mem => (run.pool.held r
      mem).deeper ?_, run.pool.mine, fun r mem u at_ => ?_⟩, run.fresh, run.site, run.off, ?_,
      fun r mem u at_ => ?_, fun r _ _ _ => rfl, top, thread, run.index⟩, run.coins⟩
  · rcases near mem with rfl | mem
    · exact ⟨_, .head _, .refl⟩
    · obtain ⟨u, at_, part⟩ := whole r mem
      exact ⟨u, .tail _ at_, part⟩
  · rcases List.mem_append.mp mem with mem | mem
    · rcases near mem with rfl | mem
      · exact ⟨_, .head _, .refl⟩
      · obtain ⟨u, at_, part⟩ := whole r mem
        exact ⟨u, .tail _ (List.mem_append_left _ at_), part⟩
    · obtain ⟨u, at_, part⟩ := wide r mem
      exact ⟨u, .tail _ at_, part⟩
  · have := run.now.stack.low
    rw [frame_nat (by omega)]
    omega
  · have away := run.pool.away r mem
    rcases List.mem_append.mp at_ with at_ | at_
    · rcases near at_ with rfl | at_
      · exact apart_swap (beside (run.pool.held r mem))
      · exact away_parts away (fun r mem => by
          obtain ⟨u, at_, part⟩ := whole r mem
          exact ⟨u, List.mem_append_left _ at_, part⟩) u at_
    · exact away_parts away wide u at_
  · refine List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨p₁.1 _ (.head _),
      List.forall_mem_cons.mpr ⟨p₁.1 _ (.tail _ (.head _)), List.forall_mem_cons.mpr ⟨?_, one⟩⟩⟩,
      List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨p₂.1 _ (.head _),
        List.forall_mem_cons.mpr ⟨?_, two⟩⟩, List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
          ⟨?_, three⟩, List.pairwise_cons.mpr ⟨fun r mem => beside (own r mem), apart⟩⟩⟩⟩
    · exact apart_swap (beside (fixed _ (.head _)))
    · exact apart_swap (beside (fixed _ (.tail _ (.head _))))
    · exact apart_swap (beside (fixed _ (.tail _ (.tail _ (.head _)))))
  · rcases near at_ with rfl | at_
    · exact apart_swap (beside (rest r mem))
    · rcases List.mem_append.mp mem with mem | mem
      · rcases mem_ranges.mp at_ with at_ | at_
        · simp only [holdRanges, List.mem_cons, List.not_mem_nil, or_false] at at_
          rcases at_ with rfl | rfl | rfl
          · exact apart_swap (one' r mem)
          · exact apart_swap (two' r mem)
          · exact apart_swap (three' r mem)
        · exact far r mem u at_
      · exact away_parts (run.clear r mem) whole u at_

/-- The caller goes on with the new objects `g` of the callee. Nothing is said about coins. -/
theorem HoldState.leave (was : HoldState G V S H f n s t l W depth e q m)
    (run : HoldState G V S (H.inner sp b m) f' n' s' t' l' W' d e' q' m')
    (use : ∀ r ∈ a, r ∈ f') (cover : ∀ r ∈ f, ∀ x, Hits r x → ∃ u ∈ a ++ b, Hits u x)
    (sub : g.Sublist f') (news : ∀ r ∈ g, r ∈ n') (away : ∀ r ∈ g, Away r a)
    (top : q'' 2 = H.sp) (thread : q'' 27 = G.thread) :
    HoldState G V S H (g ++ f) n' s' t' l' W' depth e' q'' m' := by
  have mem_f {r : Word × Nat} (mem : r ∈ f) {x : Word} (hit : Hits r x) :
      ∃ u ∈ holdRanges H.i H.v f' ++ (b ++ H.kept), Hits u x := by
    obtain ⟨u, one, other⟩ := cover r mem x hit
    rcases List.mem_append.mp one with one | one
    · exact ⟨u, List.mem_append_left _ (mem_ranges.mpr (.inr (use u one))), other⟩
    · exact ⟨u, List.mem_append_right _ (List.mem_append_left _ one), other⟩
  have reach {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v (g ++ f) ++ H.kept) {x : Word}
      (hit : Hits r x) : ∃ u ∈ holdRanges H.i H.v f' ++ (b ++ H.kept), Hits u x := by
    rcases List.mem_append.mp mem with mem | mem
    · rcases mem_ranges.mp mem with mem | mem
      · exact ⟨r, List.mem_append_left _ (mem_ranges.mpr (.inl mem)), hit⟩
      · rcases List.mem_append.mp mem with mem | mem
        · exact ⟨r, List.mem_append_left _ (mem_ranges.mpr (.inr (sub.subset mem))), hit⟩
        · exact mem_f mem hit
    · exact ⟨r, List.mem_append_right _ (List.mem_append_right _ mem), hit⟩
  have off : ∀ r ∈ g, Off G r := fun r mem => run.now.above (news r mem)
  have held : ∀ r ∈ holdRanges H.i H.v (g ++ f) ++ H.kept, Held G H.sp m' r := fun r mem x hit => by
    obtain ⟨u, one, other⟩ := reach mem hit
    have safe := run.now.held u one x other
    refine ⟨safe.live, safe.user, ?_⟩
    have high := was.now.stack.high
    rcases List.mem_append.mp mem with mem | mem
    · rcases mem_ranges.mp mem with mem | mem
      · exact (was.now.held r (List.mem_append_left _ (mem_ranges.mpr (.inl mem))) x hit).high
      · rcases List.mem_append.mp mem with mem | mem
        · exact (off r mem x hit).imp_right high.trans
        · exact (was.now.held r (List.mem_append_left _ (mem_ranges.mpr (.inr mem))) x hit).high
    · exact (was.now.held r (List.mem_append_right _ mem) x hit).high
  have able : ∀ r ∈ holdRanges H.i H.v (g ++ f), r ∈ holdRanges H.i H.v f ∨
      r ∈ holdRanges H.i H.v f' := fun r mem => by
    rcases mem_ranges.mp mem with mem | mem
    · exact .inl (mem_ranges.mpr (.inl mem))
    · rcases List.mem_append.mp mem with mem | mem
      · exact .inr (mem_ranges.mpr (.inr (sub.subset mem)))
      · exact .inl (mem_ranges.mpr (.inr mem))
  have apart {r : Word × Nat} (away : Away r (holdRanges H.i H.v f' ++ (b ++ H.kept))) :
      Away r (holdRanges H.i H.v (g ++ f) ++ H.kept) := fun u mem x hit other => by
    obtain ⟨w, one, other⟩ := reach mem other
    exact away w one x hit other
  have low := was.now.stack.low
  have was₁ := List.pairwise_cons.mp was.apart
  have was₂ := List.pairwise_cons.mp was₁.2
  have was₃ := List.pairwise_cons.mp was₂.2
  have run₁ := List.pairwise_cons.mp run.apart
  have run₂ := List.pairwise_cons.mp run₁.2
  have run₃ := List.pairwise_cons.mp run₂.2
  have join {r : Word × Nat} (one : Away r f') (two : Away r f) : Away r (g ++ f) := fun u mem =>
    (List.mem_append.mp mem).elim (fun mem => one u (sub.subset mem)) (two u)
  refine ⟨was.now.lift run.now able held, ⟨run.pool.able, fun r mem x hit => ?_, run.pool.mine,
    fun r mem => apart (run.pool.away r mem)⟩, run.fresh, run.site, run.off, ?_, fun r mem => ?_,
    fun r mem x hit => ?_, top, thread, run.index⟩
  · have safe := run.pool.held r mem x hit
    exact ⟨safe.live, safe.user, (run.index.off r mem x hit).imp_right was.now.stack.high.trans⟩
  · refine List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨was₁.1 _ (.head _),
      List.forall_mem_cons.mpr ⟨was₁.1 _ (.tail _ (.head _)), join (fun u mem => run₁.1 u
        (.tail _ (.tail _ mem))) fun u mem => was₁.1 u (.tail _ (.tail _ mem))⟩⟩,
      List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨was₂.1 _ (.head _), join (fun u mem =>
        run₂.1 u (.tail _ mem)) fun u mem => was₂.1 u (.tail _ mem)⟩, List.pairwise_cons.mpr
          ⟨join run₃.1 was₃.1, List.pairwise_append.mpr ⟨run₃.2.sublist sub, was₃.2,
            fun r mem u at_ x hit other => ?_⟩⟩⟩⟩
    obtain ⟨w, one, other⟩ := cover u at_ x other
    rcases List.mem_append.mp one with one | one
    · exact away r mem w one x hit other
    · exact run.clear w (List.mem_append_left _ one) r (mem_ranges.mpr (.inr (sub.subset mem))) x
        other hit
  · have clear := run.clear r (List.mem_append_right _ mem)
    exact fun u at_ => (mem_ranges.mp at_).elim (fun at_ => clear u (mem_ranges.mpr (.inl at_)))
      fun at_ => join (fun u at_ => clear u (mem_ranges.mpr (.inr at_)))
        (fun u at_ => was.clear r mem u (mem_ranges.mpr (.inr at_))) u at_
  · exact (run.quiet r (List.mem_append_right _ mem) x hit).trans (was.quiet r mem x hit)

/-- The caller goes on with the new objects `g` of the callee and with the coins. -/
theorem HoldRun.leave (was : HoldRun G V C S H f n s t l W c depth e q m)
    (run : HoldRun G V C S (H.inner sp b m) f' n' s' t' l' W' c' d e' q' m')
    (use : ∀ r ∈ a, r ∈ f') (cover : ∀ r ∈ f, ∀ x, Hits r x → ∃ u ∈ a ++ b, Hits u x)
    (sub : g.Sublist f') (news : ∀ r ∈ g, r ∈ n') (away : ∀ r ∈ g, Away r a)
    (top : q'' 2 = H.sp) (thread : q'' 27 = G.thread) :
    HoldRun G V C S H (g ++ f) n' s' t' l' W' c' depth e' q'' m' :=
  ⟨was.toHoldState.leave run.toHoldState use cover sub news away top thread, run.coins⟩

end BtcLean.Impl.ISA.RV64.Chain
