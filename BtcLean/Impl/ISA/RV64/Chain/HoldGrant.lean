import BtcLean.Impl.ISA.RV64.Chain.Go.Resume
import BtcLean.Impl.ISA.RV64.Chain.HoldView

/-!
  # Storage that joins the best chain

  The function maybeAcceptBlock gets storage from its caller that it only reads at first: the
  map of the block index and the caches of the transactions. Later it writes this storage, or it
  gives it to the functions for the coins.

  Checked claims:
  * `HoldState.grants_pool`: the function may write such ranges.
  * `HoldRun.release`: it can give one of its own ranges away.
  * `HoldRun.gain`: ranges that it may write join the storage of the coins.
  * `HoldRun.spend`: a call writes ranges that the function had only read so far.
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

/-- The function gives one of its ranges away. -/
theorem HoldRun.release (run : HoldRun G V C S H (r :: f) n s t l W c depth e q m) :
    HoldRun G V C S H f n s t l W c depth e q m ∧
      Pool G S H.entry H.sp (holdRanges H.i H.v f ++ H.kept) [r] m ∧ Away r s.ranges := by
  have own : r ∈ holdRanges H.i H.v (r :: f) := mem_ranges.mpr (.inr (.head _))
  have p₁ := List.pairwise_cons.mp run.apart
  have p₂ := List.pairwise_cons.mp p₁.2
  have p₃ := List.pairwise_cons.mp p₂.2
  have p₄ := List.pairwise_cons.mp p₃.2
  have away : Away r (holdRanges H.i H.v f ++ H.kept) := fun w at_ => by
    rcases List.mem_append.mp at_ with at_ | at_
    · rcases mem_ranges.mp at_ with at_ | at_
      · simp only [holdRanges, List.mem_cons, List.not_mem_nil, or_false] at at_
        rcases at_ with rfl | rfl | rfl
        · exact (p₁.1 r (.tail _ (.tail _ (.head _)))).symm
        · exact (p₂.1 r (.tail _ (.head _))).symm
        · exact (p₃.1 r (.head _)).symm
      · exact p₄.1 w at_
    · exact (run.clear w at_ r own).symm
  exact ⟨run.less (List.sublist_cons_self _ _) (fun u mem => ⟨u, mem, .refl⟩) le_rfl,
    ⟨List.forall_mem_singleton.mpr (run.now.able r own),
      List.forall_mem_singleton.mpr (run.now.held r (List.mem_append_left _ own)),
      List.forall_mem_singleton.mpr (run.now.mine r own), List.forall_mem_singleton.mpr away⟩,
    fun u mem => (run.pool.away u mem r (List.mem_append_left _ own)).symm⟩

/-- Ranges that the function may write join the storage of the coins. -/
theorem HoldRun.gain (run : HoldRun G V C S H f n s t l W c depth e q m)
    (pool : Pool G S H.entry H.sp (holdRanges H.i H.v f ++ H.kept) ks m)
    (fresh : ∀ r ∈ ks, Fresh G H.entry.mem m H.old r) (off : ∀ r ∈ ks, Off G r)
    (far : ∀ r ∈ ks, Away r s.ranges) (held : C.holds S m H.b (ks ++ s.coins) c') :
    HoldRun G V C S H f n { s with coins := ks ++ s.coins } t l W c' depth e q m := by
  have more {u : Word × Nat} (mem : u ∈ BestStore.ranges { s with coins := ks ++ s.coins }) :
      u ∈ ks ++ s.ranges := by
    rcases BestStore.mem_renew.mp mem with mem | mem
    · exact List.mem_append.mpr ((List.mem_append.mp mem).imp_right BestStore.coins_sub)
    · exact List.mem_append_right _ (BestStore.others_sub mem)
  refine ⟨⟨run.now, (pool.join run.pool).sub fun _ => more, fun u mem =>
      (List.mem_append.mp (more mem)).elim (fresh u) (run.fresh u), run.site, run.off, run.apart,
      run.clear, run.quiet, run.top, run.thread,
      run.index.renew (fun u mem => ?_) fun u mem => ?_⟩, held⟩
  · exact (List.mem_append.mp mem).elim (fun mem w at_ => far u mem w (BestStore.others_sub at_))
      (run.index.far u)
  · exact (List.mem_append.mp mem).elim (off u) fun mem => run.index.off u (BestStore.coins_sub mem)

/-- A call writes the ranges `rs` and `ws`. The function had only read those of `ws` and `hs`
so far. From now on, it can write or give away these ranges and the new ones. -/
theorem HoldRun.spend {ws : List (Word × Nat)} {out : (Nat → Word) → Memory → Prop}
    (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (grants : Grants G S H (ws ++ hs))
    (kept : ∀ r ∈ ms, r ∈ H.kept) (first : ∀ r ∈ ws ++ hs, r ∈ H.old)
    (far : ∀ r ∈ ws ++ hs, Away r ms) (far' : ∀ r ∈ ws ++ hs, Away r s.ranges)
    (apart : ∀ r ∈ ws, Away r hs)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ (rs ++ ws) k out))
    (sub : Covered rs f) (cheap : k ≤ e)
    (next : ∀ q' heap, out q' heap →
      HoldRun G V C S { H with kept := ms } f n s t l W c depth (e - k) q' heap →
      (∀ new, (∀ r ∈ new, Fresh G m heap [] r) →
        Pool G S H.entry H.sp (holdRanges H.i H.v f ++ ms) (ws ++ (hs ++ new)) heap ∧
        (∀ r ∈ ws ++ (hs ++ new), Fresh G H.entry.mem heap H.old r ∧ Off G r ∧ Away r s.ranges) ∧
        ∀ r ∈ new, Away r (ws ++ hs)) → (∀ r ∈ hs, Same r m heap) →
      Spares f rs m heap → Frozen G.p m heap → Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨pc, q, m⟩ post := by
  have inner : HoldRun G V C S { H with kept := ms } f n s t l W c depth e q m := by
    have sub : Covered (holdRanges H.i H.v f ++ ms) (holdRanges H.i H.v f ++ H.kept) :=
      fun r mem => ⟨r, List.mem_append.mpr ((List.mem_append.mp mem).imp_right (kept r)), .refl⟩
    exact ⟨⟨run.now.less (fun r mem => ⟨r, mem, .refl⟩) sub (fun r mem => ⟨r, mem, .refl⟩) le_rfl
      le_rfl, run.pool.less sub, run.fresh, run.site, run.off, run.apart,
      fun r mem => run.clear r (kept r mem), fun r mem => run.quiet r (kept r mem), run.top,
      run.thread, run.index⟩, run.coins⟩
  have own : Pool G S H.entry H.sp (holdRanges H.i H.v f ++ ms) (ws ++ hs) m := {
    able := fun r mem => (grants r mem).2.1
    held := fun r mem => run.now.held r (List.mem_append_right _ (grants r mem).1)
    mine := fun r mem => (grants r mem).2.2.2
    away := fun r mem u at_ => (List.mem_append.mp at_).elim (run.clear r (grants r mem).1 u)
      (far r mem u) }
  have wide : Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩
  have left {v : List (Word × Nat)} (h : Covered v (holdRanges H.i H.v f)) :
      Covered v (holdRanges H.i H.v f ++ ms) := fun r mem => by
    obtain ⟨u, one, part⟩ := h r mem
    exact ⟨u, List.mem_append_left _ one, part⟩
  obtain ⟨one, two, three, far₁⟩ := inner.fixed sub
  have call' : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ (rs ++ ws) k fun q' heap =>
      out q' heap ∧ ∀ x, G.heap.live m x → G.heap.live heap x) :=
    call.mono fun _ back => { back with out := ⟨back.out, back.live⟩ }
  refine leads_renew (hs := ws) (ks := hs ++ s.ranges) inner.now
    (own.sub fun _ mem => List.mem_append_left _ mem)
    ((own.sub fun _ mem => List.mem_append_right _ mem).join inner.pool)
    (fun r mem u at_ => (List.mem_append.mp at_).elim (apart r mem u)
      (far' r (List.mem_append_left _ mem) u)) call' .refl run.top run.thread wide (left wide)
      (left fun r mem => ⟨r, mem, .refl⟩) cheap
      fun q' heap top thread _ now _ spares ⟨renew, pool, bytes, result, live⟩ frozen => ?_
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ ms) (away : Away r rs) :
      Same r m heap := fun x hit => spares r mem x hit
    (outside_iff.mpr fun u one other => away u one x hit other)
  have quiet (r : Word × Nat) (mem : r ∈ ms) : Same r m heap :=
    same (List.mem_append_right _ mem) (far₁ r mem)
  have third : Same (H.v, 32) m heap :=
    same (List.mem_append_left _ (.tail _ (.tail _ (.head _)))) three
  have bytes' : ∀ r ∈ s.ranges, Same r m heap := fun r mem =>
    bytes r (List.mem_append_right _ mem)
  have next' := inner.toHoldState.next lib now (pool.sub fun _ mem => List.mem_append_right _ mem)
    inner.apart inner.clear quiet bytes' (run.index.lock.same (same (.head _) one))
    (same (.tail _ (.head _)) two)
    (fun x hit => third x ((show Part (H.v + 8#64, 24) (H.v, 32) by region) x hit))
    ((third.read (by region)).trans run.index.free) top thread
  refine next q' heap result ⟨next', coins.same run.coins fun r mem =>
    bytes' r (BestStore.coins_sub mem)⟩ (fun new fresh => ?_)
      (fun r mem => bytes r (List.mem_append_left _ mem))
      (fun r mem => spares r (List.mem_append_left _ (mem_ranges.mpr (.inr mem)))) frozen
  obtain ⟨more, near, new'⟩ := renew new fun r mem => (fresh r mem).more (List.nil_subset _)
  have past := own.later live
  have both := past.join more
  have apart' : ∀ r ∈ new, Away r (ws ++ hs) := fun r mem =>
    (fresh r mem).apart own.live fun _ mem => nomatch mem
  have old : ∀ r ∈ ws ++ hs, Fresh G H.entry.mem heap H.old r := fun r mem x hit =>
    ⟨(past.able r mem x hit).1, (past.able r mem x hit).2.1, (past.held r mem x hit).live,
      fun _ => ⟨r, first r mem, hit⟩⟩
  have order {r : Word × Nat} : r ∈ ws ++ (hs ++ new) ↔ r ∈ ws ++ hs ∨ r ∈ new := by
    rw [← List.append_assoc, List.mem_append]
  refine ⟨both.sub fun r mem => List.mem_append.mpr (order.mp mem), fun r mem => ?_, apart'⟩
  rcases order.mp mem with mem | mem
  · exact ⟨old r mem, (grants r mem).2.2.1, far' r mem⟩
  · have one := (fresh r mem).chain (m₀ := H.entry.mem) (old' := []) (fun _ mem => nomatch mem)
      run.now.live
    exact ⟨one.more (List.nil_subset _), one.off run.now.first fun _ mem => (nomatch mem),
      fun u at_ => near r mem u (List.mem_append_right _ at_)⟩

/-- A call writes the ranges `rs` and returns new objects. The function goes on with these
objects as ranges that it only reads. -/
theorem HoldRun.born (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ rs k fun q' heap =>
      ∃ j, (∀ r ∈ news j, Fresh G m heap [] r) ∧ out j q' heap))
    (sub : Covered rs f) (cheap : k ≤ e)
    (next : ∀ j q' heap, (out j q' heap ∧ (∀ r ∈ H.kept, Same r m heap) ∧ ∀ r ∈ news j,
        Fresh G H.entry.mem heap [] r ∧ Off G r ∧ Away r s.ranges ∧ Away r H.kept) →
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
  refine next j q' heap ⟨result, quiet, fun r mem => ⟨fresh r mem,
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
