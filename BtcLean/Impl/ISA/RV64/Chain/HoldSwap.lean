import BtcLean.Impl.ISA.RV64.Chain.Go.Built
import BtcLean.Impl.ISA.RV64.Chain.HoldGrant

/-!
  # A call that takes storage and returns other storage

  A function that owns the best chain gives some of its other storage to a call. The call returns
  new storage in place of it. The best chain stays the same.

  Checked claims:
  * `HoldRun.origin`: the storage is old or new.
  * `HoldRun.exchange`: the function goes on with the new storage.
  * `HoldRun.swap`: the call also takes a range that the function has written.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n rs ws ms zs : List (Word × Nat)} {s : BestStore} {t pc : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k : Nat} {q : Nat → Word} {m : Memory}
  {z : Word × Nat} {out : (Nat → Word) → Memory → Prop} {post : State → Prop}

/-- The storage that the function keeps is in use. It is old or new. -/
theorem HoldRun.origin (run : HoldRun G V C S H f n s t l W c depth e q m)
    (grants : Grants G S H ms) (first : ∀ r ∈ ms, Fresh G H.entry.mem H.base H.old r) :
    ∀ r ∈ ms, Fresh G H.entry.mem m H.old r := fun r mem x hit =>
  ⟨((grants r mem).2.1 x hit).1, ((grants r mem).2.1 x hit).2.1,
    (run.now.held r (List.mem_append_right _ (grants r mem).1) x hit).live,
    (first r mem x hit).2.2.2⟩

/-- The function gives the storage `zs ++ ws` away. It keeps the storage `ms`. The call returns
the storage `os`. -/
theorem HoldRun.exchange (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (grants : Grants G S H (ws ++ ms))
    (cell : Pool G S H.entry H.sp (holdRanges H.i H.v f ++ H.kept) zs m)
    (away : ∀ r ∈ zs, Away r s.ranges) (offs : ∀ r ∈ zs, Off G r)
    (first : ∀ r ∈ zs ++ (ws ++ ms), Fresh G H.entry.mem m H.old r) (far : ∀ r ∈ ws, Away r ms)
    (far' : ∀ r ∈ ws ++ ms, Away r s.ranges)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ (rs ++ (zs ++ ws)) k out))
    (sub : Covered rs f) (cheap : k ≤ e)
    (next : ∀ q' heap, out q' heap →
      (∀ os, (∀ r ∈ os, Fresh G m heap (zs ++ ws) r) →
        HoldRun G V C S { H with kept := os ++ ms, base := heap } f n s t l W c depth (e - k) q'
          heap ∧ Grants G S { H with kept := os ++ ms, base := heap } (os ++ ms) ∧
        (∀ r ∈ os, Away r (ms ++ s.ranges)) ∧
        ∀ r ∈ os ++ ms, Fresh G H.entry.mem heap H.old r) → (∀ r ∈ ms, Same r m heap) →
      Spares f rs m heap → Frozen G.p m heap → Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨pc, q, m⟩ post := by
  have front : Covered (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ H.kept) := fun r mem =>
    ⟨r, List.mem_append_left _ mem, .refl⟩
  have self {v : List (Word × Nat)} : Covered v v := fun r mem => ⟨r, mem, .refl⟩
  have pool := (run.toHoldState.grants_pool (ks := []) grants fun _ _ _ mem => nomatch mem).less
    (qs := holdRanges H.i H.v f) fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩
  have cell' := cell.less front
  have given := (cell'.join pool).sub (ks := zs ++ ws) fun r mem => by
    simp only [List.mem_append] at mem ⊢
    tauto
  have rest := (pool.join (run.pool.less front)).sub (ks := ms ++ s.ranges) fun r mem => by
    simp only [List.mem_append] at mem ⊢
    tauto
  have beside : ∀ r ∈ zs ++ ws, Away r (ms ++ s.ranges) := fun r mem u at_ => by
    rcases List.mem_append.mp mem with mem | mem
    · exact (List.mem_append.mp at_).elim (fun at_ => cell.away _ mem u
        (List.mem_append_right _ (grants u (List.mem_append_right _ at_)).1)) (away r mem u)
    · exact (List.mem_append.mp at_).elim (far r mem u) (far' r (List.mem_append_left _ mem) u)
  have now := run.now.less (d := depth) (k' := e) self front self le_rfl le_rfl
  have wide : Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩
  obtain ⟨one, two, three, -⟩ := run.fixed sub
  refine leads_renew now given rest beside call .refl run.top run.thread wide wide self cheap
    fun q' heap top thread _ now _ spares ⟨renew, others, bytes, result⟩ frozen => ?_
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f) (away : Away r rs) :
      Same r m heap := fun x hit => spares r mem x hit
    (outside_iff.mpr fun u one other => away u one x hit other)
  have third : Same (H.v, 32) m heap := same (.tail _ (.tail _ (.head _))) three
  have index := run.index.same lib (run.index.lock.same (same (.head _) one))
    (same (.tail _ (.head _)) two)
    (fun x hit => third x ((show Part (H.v + 8#64, 24) (H.v, 32) by region) x hit))
    ((third.read (by region)).trans run.index.free)
    fun r mem => bytes r (List.mem_append_right _ mem)
  refine next q' heap result (fun os new => ?_) (fun r mem => bytes r (List.mem_append_left _ mem))
    (fun r mem => spares r (mem_ranges.mpr (.inr mem))) frozen
  obtain ⟨more, near, -⟩ := renew os new
  have maps : Pool G S H.entry H.sp (holdRanges H.i H.v f) ((os ++ ms) ++ s.ranges) heap :=
    (more.join others).sub fun r mem => by
      simp only [List.mem_append] at mem ⊢
      tauto
  refine ⟨⟨⟨?_, ?_, ?_, run.site, run.off, run.apart, ?_, fun _ _ _ _ => rfl, top, thread, index⟩,
    coins.same run.coins fun r mem => bytes r (List.mem_append_right _ (BestStore.coins_sub mem))⟩,
    fun r mem => ⟨mem, maps.able r (List.mem_append_left _ mem), ?_,
      maps.mine r (List.mem_append_left _ mem)⟩, near, fun r mem => (List.mem_append.mp mem).elim
      (fun mem => (new r mem).chain (fun u at_ => first u ?_) run.now.live) fun mem =>
        Fresh.later (first r (List.mem_append_right _ (List.mem_append_right _ mem)))
          (maps.held r (List.mem_append_left _ (List.mem_append_right _ mem))) .refl⟩
  · refine { now with held := fun r mem => ?_ }
    exact (List.mem_append.mp mem).elim (now.held r) fun mem =>
      maps.held r (List.mem_append_left _ mem)
  · have own := maps.sub (ks := s.ranges) fun r mem => List.mem_append_right _ mem
    refine { own with away := fun r mem u at_ => ?_ }
    rcases List.mem_append.mp at_ with at_ | at_
    · exact own.away r mem u at_
    · rcases List.mem_append.mp at_ with at_ | at_
      · exact (near u at_ r (List.mem_append_right _ mem)).symm
      · exact (far' u (List.mem_append_right _ at_) r mem).symm
  · exact fun r mem => Fresh.later (run.fresh r mem) (maps.held r (List.mem_append_right _ mem))
      .refl
  · exact fun r mem => maps.away r (List.mem_append_left _ mem)
  · rcases List.mem_append.mp mem with mem | mem
    · exact (new r mem).off run.now.world fun o one => (List.mem_append.mp one).elim (offs o)
        fun one => (grants o (List.mem_append_left _ one)).2.2.1
    · exact (grants r (List.mem_append_right _ mem)).2.2.1
  · exact (List.mem_append.mp at_).elim (List.mem_append_left _) fun at_ =>
      List.mem_append_right _ (List.mem_append_left _ at_)

/-- The function also gives the range `z` away, which it has written. -/
theorem HoldRun.swap (run : HoldRun G V C S H (z :: f) n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (grants : Grants G S H (ws ++ ms))
    (old : z ∈ H.old) (off : Off G z)
    (first : ∀ r ∈ ws ++ ms, Fresh G H.entry.mem H.base H.old r) (far : ∀ r ∈ ws, Away r ms)
    (far' : ∀ r ∈ ws ++ ms, Away r s.ranges)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ (rs ++ (z :: ws)) k out))
    (sub : Covered rs f) (cheap : k ≤ e)
    (next : ∀ q' heap, out q' heap →
      (∀ os, (∀ r ∈ os, Fresh G m heap (z :: ws) r) →
        HoldRun G V C S { H with kept := os ++ ms, base := heap } f n s t l W c depth (e - k) q'
          heap ∧ Grants G S { H with kept := os ++ ms, base := heap } (os ++ ms) ∧
        (∀ r ∈ os, Away r (ms ++ s.ranges)) ∧
        ∀ r ∈ os ++ ms, Fresh G H.entry.mem heap H.old r) → (∀ r ∈ ms, Same r m heap) →
      Spares f rs m heap → Frozen G.p m heap → Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨pc, q, m⟩ post := by
  obtain ⟨run, cell, away⟩ := run.release
  refine run.exchange (zs := [z]) lib coins grants cell (List.forall_mem_singleton.mpr away)
    (List.forall_mem_singleton.mpr off) (List.forall_mem_cons.mpr ⟨fun y hit => ?_,
      run.origin grants first⟩) far far' call sub cheap next
  exact ⟨(cell.able _ (.head _) y hit).1, (cell.able _ (.head _) y hit).2.1,
    (cell.held _ (.head _) y hit).live, fun _ => ⟨z, old, hit⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
