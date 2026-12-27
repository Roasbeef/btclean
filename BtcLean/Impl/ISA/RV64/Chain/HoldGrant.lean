import BtcLean.Impl.ISA.RV64.Chain.HoldView

/-!
  # Storage that joins the best chain

  The function maybeAcceptBlock gets storage from its caller that it only reads at first: the
  map of the block index and the caches of the transactions. Later it writes this storage, or it
  gives it to the functions for the coins.

  Checked claims:
  * `HoldState.grants_pool`: the function may write such ranges.
  * `HoldRun.adopt`: one of its own ranges joins the storage of the coins.
  * `HoldRun.born`: a call returns new objects. The function reads them only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function reads the ranges `ms` only, but its caller has allowed it to write them. -/
def Grants (G : Program) (S : Given) (H : HoldSite) (ms : List (Word × Nat)) : Prop :=
  ∀ r ∈ ms, r ∈ H.kept ∧ Able G S r ∧ Off G r ∧
    ∀ x, Hits r x → G.heap.Safe H.entry.base H.entry.mem x → ¬Outside H.entry.writes x

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n ms ks rs hs : List (Word × Nat)} {s : BestStore} {t pc : Word} {l : List BlockHeader}
  {W : Word → Word} {c c' : CoinState} {depth e k : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {r : Word × Nat} {ι : Type} {news : ι → List (Word × Nat)}
  {out : ι → (Nat → Word) → Memory → Prop}

/-- The function may write these ranges. The other kept ranges `ks` do not meet them. -/
theorem HoldState.grants_pool (h : HoldState G V S H f n s t l W depth e q m)
    (grants : Grants G S H ms) (far : ∀ r ∈ ms, Away r ks) :
    Pool G S H.entry H.sp (holdRanges H.i H.v f ++ ks) ms m where
  able r mem := (grants r mem).2.1
  held r mem := h.now.held r (List.mem_append_right _ (grants r mem).1)
  mine r mem := (grants r mem).2.2.2
  away r mem u at_ := (List.mem_append.mp at_).elim (h.clear r (grants r mem).1 u)
    (far r mem u)

/-- One of the ranges of the function joins the storage of the coins. -/
theorem HoldRun.adopt (run : HoldRun G V C S H (r :: f) n s t l W c depth e q m)
    (fresh : Fresh G H.entry.mem m H.old r) (off : Off G r)
    (held : C.holds S m H.b (r :: s.coins) c') :
    HoldRun G V C S H f n { s with coins := r :: s.coins } t l W c' depth e q m := by
  have inner {u : Word × Nat} (mem : u ∈ holdRanges H.i H.v f) :
      u ∈ holdRanges H.i H.v (r :: f) := by
    rcases mem_ranges.mp mem with mem | mem
    · exact mem_ranges.mpr (.inl mem)
    · exact mem_ranges.mpr (.inr (.tail _ mem))
  have own : r ∈ holdRanges H.i H.v (r :: f) := mem_ranges.mpr (.inr (.head _))
  have wide {u : Word × Nat} (mem : u ∈ holdRanges H.i H.v f ++ H.kept) :
      u ∈ holdRanges H.i H.v (r :: f) ++ H.kept :=
    (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _ (inner mem))
      (List.mem_append_right _)
  have order : (holdRanges H.i H.v f).Pairwise Apart ∧ Away r (holdRanges H.i H.v f) := by
    have p₁ := List.pairwise_cons.mp run.apart
    have p₂ := List.pairwise_cons.mp p₁.2
    have p₃ := List.pairwise_cons.mp p₂.2
    have p₄ := List.pairwise_cons.mp p₃.2
    refine ⟨run.apart.sublist (((List.sublist_cons_self _ _).cons_cons _).cons_cons _ |>.cons_cons
      _), List.forall_mem_cons.mpr ⟨(p₁.1 r (by simp)).symm, List.forall_mem_cons.mpr
        ⟨(p₂.1 r (by simp)).symm, List.forall_mem_cons.mpr ⟨(p₃.1 r (by simp)).symm, p₄.1⟩⟩⟩⟩
  have away : Away r (holdRanges H.i H.v f ++ H.kept) := fun w at_ =>
    (List.mem_append.mp at_).elim (order.2 w) fun at_ => (run.clear w at_ r own).symm
  have more {u : Word × Nat} (mem : u ∈ BestStore.ranges { s with coins := r :: s.coins }) :
      u = r ∨ u ∈ s.ranges := by
    rcases BestStore.mem_renew.mp mem with mem | mem
    · exact (List.mem_cons.mp mem).imp_right BestStore.coins_sub
    · exact .inr (BestStore.others_sub mem)
  refine ⟨⟨run.now.less (fun u mem => ⟨u, inner mem, .refl⟩) (fun u mem => ⟨u, wide mem, .refl⟩)
    (fun u mem => ⟨u, mem, .refl⟩) le_rfl le_rfl, ⟨fun u mem => ?_, fun u mem => ?_,
      fun u mem => ?_, fun u mem => ?_⟩, fun u mem => ?_, run.site, run.off, order.1,
      fun u mem w at_ => run.clear u mem w (inner at_), run.quiet, run.top, run.thread,
      run.index.renew (fun u mem => ?_) fun u mem => ?_⟩, held⟩
  · exact (more mem).elim (· ▸ run.now.able r own) (run.pool.able u)
  · exact (more mem).elim (· ▸ run.now.held r (List.mem_append_left _ own)) (run.pool.held u)
  · exact (more mem).elim (· ▸ run.now.mine r own) (run.pool.mine u)
  · exact (more mem).elim (· ▸ away) fun mem w at_ => run.pool.away u mem w (wide at_)
  · exact (more mem).elim (· ▸ fresh) (run.fresh u)
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact fun w at_ => (run.pool.away w (BestStore.others_sub at_) u
        (List.mem_append_left _ own)).symm
    · exact run.index.far u mem
  · exact (List.mem_cons.mp mem).elim (· ▸ off) fun mem => run.index.off u (BestStore.coins_sub mem)

/-- A call writes the ranges `rs` and returns new objects. The function goes on with these
objects as ranges that it only reads. -/
theorem HoldRun.born (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ rs k fun q' heap =>
      ∃ j, (∀ r ∈ news j, Fresh G m heap [] r) ∧ out j q' heap))
    (sub : Covered rs f) (cheap : k ≤ e)
    (next : ∀ j q' heap, (out j q' heap ∧ ∀ r ∈ news j, Fresh G H.entry.mem heap [] r ∧ Off G r ∧
        Away r s.ranges ∧ Away r H.kept) →
      HoldRun G V C S (H.hosting (news j) heap) f n s t l W c depth (e - k) q' heap →
      Spares f rs m heap → Frozen G.p m heap → Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨pc, q, m⟩ post := by
  have none {v : List (Word × Nat)} : Covered [] v := fun _ mem => (nomatch mem)
  have wide : Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩
  have left {v : List (Word × Nat)} (h : Covered v (holdRanges H.i H.v f)) :
      Covered v (holdRanges H.i H.v f ++ H.kept) := fun r mem => by
    obtain ⟨u, one, part⟩ := h r mem
    exact ⟨u, List.mem_append_left _ one, part⟩
  obtain ⟨one, two, three, far⟩ := run.fixed sub
  rw [← List.append_nil rs] at call
  refine leads_renew (rs := rs) (hs := []) run.now .nil run.pool (fun _ mem => (nomatch mem))
    call .refl run.top run.thread wide (left wide)
      (left fun r mem => ⟨r, mem, .refl⟩) cheap
      fun q' heap top thread _ now _ spares ⟨renew, pool, bytes, j, new, result⟩ frozen => ?_
  obtain ⟨own, near, fresh⟩ := renew (news j) new
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept) (away : Away r rs) :
      Same r m heap := fun x hit => spares r mem x hit
    (outside_iff.mpr fun u one other => away u one x hit other)
  have quiet (r : Word × Nat) (mem : r ∈ H.kept) : Same r m heap :=
    same (List.mem_append_right _ mem) (far r mem)
  have third : Same (H.v, 32) m heap :=
    same (List.mem_append_left _ (.tail _ (.tail _ (.head _)))) three
  have next' := run.toHoldState.next lib now pool run.apart run.clear quiet bytes
    (run.index.lock.same (same (.head _) one)) (same (.tail _ (.head _)) two)
    (fun x hit => third x ((show Part (H.v + 8#64, 24) (H.v, 32) by region) x hit))
    ((third.read (by region)).trans run.index.free) top thread
  refine next j q' heap ⟨result, fun r mem => ⟨fresh r mem,
      (fresh r mem).off run.now.first fun _ mem => (nomatch mem), near r mem,
      fun u at_ => own.away r mem u (List.mem_append_right _ at_)⟩⟩
    ⟨⟨{ now with held := fun r mem => ?_ }, { pool with away := ?_ },
      next'.fresh, run.site, run.off, run.apart, fun r mem => ?_, fun r _ _ _ => rfl, top, thread,
        next'.index⟩, coins.same run.coins fun r mem => bytes r (BestStore.coins_sub mem)⟩
          (fun r mem => spares r (List.mem_append_left _ (mem_ranges.mpr (.inr mem)))) frozen
  · rcases List.mem_append.mp mem with mem | mem
    · exact now.held r (List.mem_append_left _ mem)
    · rcases List.mem_append.mp mem with mem | mem
      · exact own.held r mem
      · exact now.held r (List.mem_append_right _ mem)
  · intro r mem u at_
    rcases List.mem_append.mp at_ with at_ | at_
    · exact pool.away r mem u (List.mem_append_left _ at_)
    · rcases List.mem_append.mp at_ with at_ | at_
      · exact (near u at_ r mem).symm
      · exact pool.away r mem u (List.mem_append_right _ at_)
  · rcases List.mem_append.mp mem with mem | mem
    · exact fun u at_ => own.away r mem u (List.mem_append_left _ at_)
    · exact run.clear r mem

end BtcLean.Impl.ISA.RV64.Chain
