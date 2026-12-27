import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.RV64.Chain.HoldGrant

/-!
  # A new block node becomes an input

  The function maybeAcceptBlock makes a node for a new header. The fields of the node never
  change again, except for the status. So the rest of the function is a run of its own with more
  inputs.

  Checked claims:
  * `HoldRun.own`: the run for the rest of the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The fixed values of the rest of a function. The function writes the ranges `f`, and it reads
the ranges `ms` at first. The ranges of the best chain are those of `old`. -/
abbrev HoldSite.rest (H : HoldSite) (m : Memory) (cost : Nat) (f ms old : List (Word × Nat)) :
    HoldSite where
  entry := ⟨H.entry.base, holdRanges H.i H.v f ++ (ms ++ old), cost, m⟩
  old := ms ++ old
  kept := ms
  base := m
  b := H.b
  i := H.i
  v := H.v
  sp := H.sp

/-- The storage with one more status byte. -/
abbrev BestStore.grow (s : BestStore) (a : Word) : BestStore :=
  { s with status := (a + 112#64, 1) :: s.status }

variable {G : Program} {V : IndexView} {C : CoinView} {S S' : Given} {H : HoldSite}
  {f n ms ns : List (Word × Nat)} {s : BestStore} {t pc a w v : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q u : Nat → Word} {m : Memory}

/-- More inputs keep the index and the view. -/
theorem BestIndex.lift {i v : Word} (h : BestIndex G V S m i v s t l W) (e : Extends S S') :
    BestIndex G V S' m i v s t l W :=
  { h with
    dirty := fun x mem => (h.dirty x mem).imp_right fun ⟨y, r, chain⟩ => ⟨y, r, e.chain chain⟩
    view := e.viewIn h.view }

/-- The object at `a` is a new node, and the new objects `ns` belong to it. All but the status
become inputs. -/
theorem HoldRun.own (run : HoldRun G V C S H ((a, 120) :: f) n s t l W c depth e q m)
    (coins : CoinLibrary G V C H.b) (grants : Grants G S H ms)
    (made : ∀ r ∈ (a, 120) :: ns, Fresh G H.entry.mem m [] r) (kept : ∀ r ∈ ns, r ∈ H.kept)
    (near : ∀ r ∈ ms, Away r ns) (near' : ∀ r ∈ s.ranges, Away r ns)
    (far : ∀ r ∈ ms, Away r s.ranges) (first : ∀ r ∈ ms, r ∈ H.old) (base : u 2 = H.entry.base)
    (obj : Owned G.p.readable G.p.writable 8 (a, 120)) :
    HoldRun G V C (S.keep m ((a, 112) :: ns)) (H.rest m e f ms (s.grow a).ranges) f []
      (s.grow a) t l (Function.update W a (readLE m (a + 112#64) 1)) c depth e q m ∧
    Grants G (S.keep m ((a, 112) :: ns)) (H.rest m e f ms (s.grow a).ranges) ms ∧
    (∀ r ∈ ms ++ (s.grow a).ranges, Fresh G H.entry.mem m H.old r) ∧
    ∀ out o, Returned G ⟨pc, u, m⟩ (H.rest m e f ms (s.grow a).ranges).entry.writes e out o →
      Returned G ⟨pc, u, H.entry.mem⟩ H.entry.writes H.entry.cost out o := by
  have more : Extends S (S.keep m ((a, 112) :: ns)) := extends_keep run.now.world.still
  have byte : Part (a + 112#64, 1) (a, 120) := by region
  have field : Part (a, 112) (a, 120) := by region
  have inside : (a, 120) ∈ holdRanges H.i H.v ((a, 120) :: f) :=
    .tail _ (.tail _ (.tail _ (.head _)))
  have old := run.clear
  obtain ⟨run, node, away⟩ := run.release
  have front : Covered (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ H.kept) := fun r mem =>
    ⟨r, List.mem_append_left _ mem, .refl⟩
  have one : Pool G S H.entry H.sp (holdRanges H.i H.v f) [(a + 112#64, 1)] m := {
    able := List.forall_mem_singleton.mpr ((node.able _ (.head _)).part byte)
    held := List.forall_mem_singleton.mpr fun x hit => node.held _ (.head _) x (byte x hit)
    mine := List.forall_mem_singleton.mpr fun x hit => node.mine _ (.head _) x (byte x hit)
    away := List.forall_mem_singleton.mpr fun u at_ => (node.away _ (.head _) u
      (List.mem_append_left _ at_)).mono byte }
  have maps := (run.toHoldState.grants_pool (ks := []) grants fun _ _ _ mem => nomatch mem).less
    (qs := holdRanges H.i H.v f) fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩
  have order {r : Word × Nat} (mem : r ∈ (s.grow a).ranges) :
      r = (a + 112#64, 1) ∨ r ∈ s.ranges := by
    simp only [BestStore.ranges, List.cons_append, List.mem_cons] at mem ⊢
    tauto
  have pool : Pool G S H.entry H.sp (holdRanges H.i H.v f) (ms ++ (s.grow a).ranges) m :=
    (maps.join (one.join (run.pool.less front))).sub fun r mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ mem
      · refine List.mem_append_right _ ((order mem).elim (fun eq => ?_) (.tail _))
        rw [eq]
        exact .head _
  have last : ∀ r ∈ (a, 112) :: ns, Lasting G m r := List.forall_mem_cons.mpr
    ⟨((made _ (.head _)).lasting run.now.first fun _ mem => (nomatch mem)).part field,
      fun r mem => (made r (.tail _ mem)).lasting run.now.first fun _ mem => (nomatch mem)⟩
  have now : Now G S ⟨u 2, H.entry.writes, H.entry.cost, H.entry.mem⟩ H.sp depth
      (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ H.kept) n e m := by
    rw [base]
    exact run.now
  have self {v : List (Word × Nat)} : Covered v v := fun r mem => ⟨r, mem, .refl⟩
  have pool' : Pool G S ⟨u 2, H.entry.writes, H.entry.cost, H.entry.mem⟩ H.sp
      (holdRanges H.i H.v f) (ms ++ (s.grow a).ranges) m := by
    rw [base]
    exact pool
  have far₀ : ∀ r ∈ ms ++ (s.grow a).ranges, Away r ((a, 112) :: ns) := fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact List.forall_mem_cons.mpr ⟨((old r (grants r mem).1 _ inside).symm.mono field).symm,
        near r mem⟩
    · rcases order mem with rfl | mem
      · exact List.forall_mem_cons.mpr ⟨by region, fun u at_ =>
          (old u (kept u at_) _ inside).symm.mono byte⟩
      · exact List.forall_mem_cons.mpr ⟨((away r mem).mono field).symm, near' r mem⟩
  obtain ⟨own, pool₂, fresh, finish⟩ := (now.less self front self le_rfl le_rfl).own_run (r := u)
    (pc := pc) pool' last self self (fun r mem => List.forall_mem_cons.mpr
      ⟨((node.away _ (.head _) r (List.mem_append_left _ mem)).mono field).symm, fun u at_ =>
        (run.clear u (kept u at_) r mem).symm⟩) far₀
  rw [base] at own pool₂
  have mapsAway : ∀ r ∈ ms, Away r (holdRanges H.i H.v f) := maps.away
  have cross : ∀ r ∈ ms, Away r (s.grow a).ranges := fun r mem u at_ => by
    rcases order at_ with rfl | at_
    · exact ((old r (grants r mem).1 _ inside).symm.mono byte).symm
    · exact far r mem u at_
  have apart' : ∀ r ∈ s.ranges, Apart (a + 112#64, 1) r := fun r mem => (away r mem).mono byte
  have plain : Fresh G H.entry.mem m [] (a + 112#64, 1) := (made _ (.head _)).part byte
  have index := run.index
  refine ⟨⟨⟨{ own with held := fun r mem => ?_ }, { pool₂ with
      able := fun r mem => pool₂.able r (List.mem_append_right _ mem)
      held := fun r mem => pool₂.held r (List.mem_append_right _ mem)
      mine := fun r mem => pool₂.mine r (List.mem_append_right _ mem)
      away := fun r mem u at_ => (List.mem_append.mp at_).elim
        (pool₂.away r (List.mem_append_right _ mem) u) fun at_ => (cross u at_ r mem).symm },
      fun r mem x hit => ?_, { run.site with
        own := more.within run.site.own
        index := (more.read (run.site.own.part (by region))).trans run.site.index
        view := (more.read (run.site.own.part (by region))).trans run.site.view }, run.off,
      run.apart, mapsAway, fun _ _ _ _ => rfl,
      run.top, run.thread, { index.lift more with
        dirty := fun x mem => ((index.lift more).dirty x mem).imp_left (.tail _)
        bytes := List.forall_mem_cons.mpr ⟨by region, index.bytes⟩
        status := fun x mem => ?_
        single := fun r mem u at_ ne => ?_
        apart := fun r mem => ?_
        apart₁ := fun r mem u at_ => ?_
        off := fun r mem => ?_ }⟩, coins.extend run.coins more⟩, fun r mem => ?_, ?_, finish⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact own.held r mem
    · exact pool₂.held r (List.mem_append_left _ mem)
  · obtain ⟨able, plain, live, -⟩ :=
      fresh r (List.mem_append_right _ (List.mem_append_right _ mem)) x hit
    exact ⟨able, plain, live, fun _ => ⟨r, List.mem_append_right _ mem, hit⟩⟩
  · by_cases eq : x = a
    · rw [eq, Function.update_self]
    · rw [Function.update_of_ne eq]
      refine index.status x ((List.mem_cons.mp mem).resolve_left fun same => eq ?_)
      have := (Prod.mk.inj same).1
      bv_omega
  · rcases List.mem_cons.mp mem with rfl | mem <;> rcases List.mem_cons.mp at_ with rfl | at_
    · exact absurd rfl ne
    · exact apart' u (BestStore.rest_sub (BestStore.rest_status at_))
    · exact (apart' r (BestStore.rest_sub (BestStore.rest_status mem))).symm
    · exact index.single r mem u at_ ne
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact (apart' _ (.head _)).symm
    · exact index.apart r mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact apart' u (.tail _ (List.mem_append_right _ at_))
    · exact index.apart₁ r mem u at_
  · rcases order mem with rfl | mem
    · exact plain.off run.now.first fun _ mem => nomatch mem
    · exact index.off r mem
  · exact ⟨mem, pool₂.able r (List.mem_append_left _ mem), (grants r mem).2.2.1,
      pool₂.mine r (List.mem_append_left _ mem)⟩
  · intro r mem
    rcases List.mem_append.mp mem with at_ | at_
    · exact fun x hit => ⟨(grants r at_).2.1 x hit |>.1, (grants r at_).2.1 x hit |>.2.1,
        (maps.held r at_ x hit).live, fun _ => ⟨r, first r at_, hit⟩⟩
    · rcases order at_ with rfl | at_
      · exact plain.more (List.nil_subset _)
      · exact run.fresh r at_

end BtcLean.Impl.ISA.RV64.Chain
