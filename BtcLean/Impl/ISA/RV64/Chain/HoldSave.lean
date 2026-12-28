import BtcLean.Impl.ISA.RV64.Chain.HoldUndo
import BtcLean.Impl.ISA.RV64.Chain.SaveLibrary

/-!
  # Calls of a function that saves a new block

  Checked claims:
  * `HoldRun.save`: the database saves a block.
  * `HoldRun.notice`: the subscribers of the BlockChain get a block. They may use all locks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t x g : Word} {W : Word → Word}
  {l : List BlockHeader} {c : CoinState} {depth e T j : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {B : BtcLean.Block}

/-- The database saves the block whose address is in the closure at X11. -/
theorem HoldRun.save (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (save : SaveLibrary G V C H.b g)
    (code : Linked G.p C.code m) (site : SaveSite G S H.b g) (deep : C.deep ≤ depth)
    (sub : Covered [(q 2 + 8#64, 24)] f) (use : Covered [(q 11, 16)] f)
    (separate : Apart (q 2 + 8#64, 24) (q 11, 16))
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 24))
    (object : Shown G.p.readable 8 (q 11, 16)) (arg : q 10 = readLE S.start (H.b + 40#64) 8)
    (one : readLE m (q 11) 8 = 0x2dc2b8#64) (two : readLE m (q 11 + 8#64) 8 = x)
    (block : c.blocks x B j) (new : c.stored B.header.hash = none)
    (link : (q 1).toNat % 2 = 0) (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 2 + 8#64, 24)] s t l W (c.count + B.size) depth
      (e - C.cost T) m (q 1) (fun q _ => q 10 = 0#64)
      (fun _ _ => { c with stored := Function.update c.stored B.header.hash (some B) }) post) :
    Leads G.p G.lib ⟨g, q, m⟩ post :=
  run.grown lib coins (save.save S q m x s.coins c B j (run.ready link sub use deep
    ((coins.mono fits).trans cheap) ⟨List.forall_mem_singleton.mpr separate, trivial⟩) run.able
      spill site arg object one two run.coins block new code) sub fits cheap next

/-- The subscribers of the BlockChain get the block at X13. -/
theorem HoldRun.notice (run : HoldRun G V C S H f n s t (C.after c.chain).headers W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (save : SaveLibrary G V C H.b g)
    (code : Linked G.p C.code m) (deep : C.deep ≤ depth)
    (sub : Covered [(H.sp + 8#64, 32), (H.b + 124#64, 24)] f)
    (separate : Apart (H.sp + 8#64, 32) (H.b + 124#64, 24))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 8#64, 32))
    (arg : q 10 = H.b) (kind : q 11 = 0#64) (type : q 12 = 0x555860#64)
    (lock : LockAt m (H.b + 124#64) 0#64 0#64 0#64) (settled : c.ahead = none)
    (block : c.blocks (q 13) B j) (link : (q 1).toNat % 2 = 0) (fits : c.count + B.size ≤ T)
    (cheap : C.cost T ≤ e)
    (next : ∀ cs k q' heap, k ≤ c.count + B.size ∧ LockAt heap (H.b + 124#64) 0#64 0#64 0#64 →
      HoldRun G V C S H f n { s with coins := cs } t (C.after c.chain).headers W
        { c with count := k } depth (e - C.cost T) q' heap →
      Spares f [(H.sp + 8#64, 32), (H.b + 124#64, 24)] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) : Leads G.p G.lib ⟨0x2ed5c8#64, q, m⟩ post := by
  have le := coins.mono fits
  have top := run.top
  obtain ⟨one, two, three, far⟩ := run.fixed sub
  have a₁ := List.pairwise_cons.mp run.apart
  have a₂ := List.pairwise_cons.mp a₁.2
  have a₃ := List.pairwise_cons.mp a₂.2
  have first : Apart (H.i + 24#64, 24) (H.v, 32) := a₁.1 _ (.tail _ (.head _))
  have rest {r : Word × Nat} (mem : r ∈ [(H.sp + 8#64, 32), (H.b + 124#64, 24)]) :
      Apart r (H.i + 24#64, 24) ∧ Apart r (H.v, 32) :=
    ⟨(one r mem).symm, (three r mem).symm⟩
  have wide : Covered [(H.sp + 8#64, 32), (H.b + 124#64, 24), (H.i + 24#64, 24), (H.v, 4)]
      (holdRanges H.i H.v f) := by
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr
      ⟨⟨_, .head _, .refl⟩, List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.head _)),
        .head (by decide)⟩⟩⟩⟩
    · obtain ⟨u, at_, part⟩ := sub _ (.head _)
      exact ⟨u, .tail _ (.tail _ (.tail _ at_)), part⟩
    · obtain ⟨u, at_, part⟩ := sub _ (.tail _ (.head _))
      exact ⟨u, .tail _ (.tail _ (.tail _ at_)), part⟩
  have left {v : List (Word × Nat)} (h : Covered v (holdRanges H.i H.v f)) :
      Covered v (holdRanges H.i H.v f ++ H.kept) := fun r mem => by
    obtain ⟨u, at_, part⟩ := h r mem
    exact ⟨u, List.mem_append_left _ at_, part⟩
  have order : Separate [(H.sp + 8#64, 32), (H.b + 124#64, 24), (H.i + 24#64, 24),
      (H.v, 4)] [] := by
    obtain ⟨r₁, r₂⟩ := rest (.head _)
    obtain ⟨r₃, r₄⟩ := rest (.tail _ (.head _))
    refine separate_of ?_ fun _ _ _ mem => nomatch mem
    have part : Part (H.v, 4) (H.v, 32) := .head (by decide)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨separate, r₁, r₂.mono_right part⟩, ⟨r₃, r₄.mono_right part⟩, first.mono_right part⟩
  have ready := run.now.ready_pool (rs := [(H.sp + 8#64, 32), (H.b + 124#64, 24),
    (H.i + 24#64, 24), (H.v, 4)]) (qs := []) (d := C.deep) (cost := C.cost (c.count + B.size))
    run.pool .refl link top run.thread wide (left wide) (fun _ mem => nomatch mem) deep
    (le.trans cheap) order
  have call := save.notice S q m H.i H.v t s W c B j (by rw [top]; exact ready) run.able
    (by rw [top]; exact spill) arg kind type run.site lock run.index run.coins settled block code
  rw [top] at call
  refine leads_renew run.now (run.pool.sub fun _ => BestStore.coins_sub)
    (run.pool.sub fun _ => BestStore.others_sub) run.index.far call .refl top run.thread wide
    (left wide) (left fun r mem => ⟨r, mem, .refl⟩) (le.trans cheap)
    fun q' heap top' thread _ now _ spares ⟨renew, others, bytes, result⟩ frozen => ?_
  obtain ⟨free, lock', view, cs, k, few, new, held⟩ := result
  obtain ⟨own, away, new⟩ := renew cs new
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept)
      (away : Away r [(H.sp + 8#64, 32), (H.b + 124#64, 24), (H.i + 24#64, 24), (H.v, 4)]) :
      Same r m heap := fun x hit => spares r mem x hit
    (outside_iff.mpr fun u one other => away u one x hit other)
  have part : Part (H.v, 4) (H.v, 32) := .head (by decide)
  have near {r : Word × Nat} (away : Away r [(H.sp + 8#64, 32), (H.b + 124#64, 24)])
      (one : Apart r (H.i + 24#64, 24)) (two : Apart r (H.v, 32)) :
      Away r [(H.sp + 8#64, 32), (H.b + 124#64, 24), (H.i + 24#64, 24), (H.v, 4)] :=
    away_cons (away _ (.head _)) (away_cons (away _ (.tail _ (.head _)))
      (away_cons one (away_cons (two.mono_right part) away_nil)))
  have second : Same (H.i + 56#64, 8) m heap := same (.tail _ (.head _))
    (near two (a₁.1 _ (.head _)).symm (a₂.1 _ (.head _)))
  have third : Same (H.v + 8#64, 24) m heap := fun x hit => by
    refine spares (H.v, 32) (List.mem_append_left _ (.tail _ (.tail _ (.head _)))) x
      ((show Part (H.v + 8#64, 24) (H.v, 32) by region) x hit)
      (outside_iff.mpr fun u one other => ?_)
    have small : Part (H.v + 8#64, 24) (H.v, 32) := by region
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl | rfl
    · exact three _ (.head _) x (small x hit) other
    · exact three _ (.tail _ (.head _)) x (small x hit) other
    · exact first x other (small x hit)
    · exact (show Apart (H.v + 8#64, 24) (H.v, 4) by region) x hit other
  have quiet : ∀ r ∈ H.kept, Same r m heap := fun r mem =>
    same (List.mem_append_right _ mem) (near (far r mem) (run.clear r mem _ (.head _))
      (run.clear r mem _ (.tail _ (.tail _ (.head _)))))
  have others' := run.index.renew (cs := []) (fun _ mem => nomatch mem) fun _ mem => nomatch mem
  have state : HoldRun G V C S H f n { s with coins := cs } t (C.after c.chain).headers W
      { c with count := k } depth (e - C.cost (c.count + B.size)) q' heap :=
    ⟨⟨now, (own.join others).sub fun r mem => List.mem_append.mpr (BestStore.mem_renew.mp mem),
      fun r mem => (BestStore.mem_renew.mp mem).elim
        (fun mem => (new r mem).trace fun o one => run.fresh o (BestStore.coins_sub one))
        fun mem => (run.fresh r (BestStore.others_sub mem)).last (others.held r mem),
      run.site, run.off, run.apart, run.clear, same_all run.quiet quiet, top', thread,
      (others'.same lib lock' second third view fun r mem =>
        bytes r ((BestStore.mem_renew.mp mem).resolve_left fun mem => nomatch mem)).renew (cs := cs)
          away fun r mem => (new r mem).off now.first fun o one =>
            run.index.off o (BestStore.coins_sub one)⟩, held⟩
  refine next cs k q' heap ⟨few, free⟩ (state.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩)
    (Nat.sub_le_sub_left le _)) (fun r mem x hit off => ?_) frozen
  refine spares r (List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem)))) x hit
    (outside_iff.mpr fun u one other => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl | rfl
  · exact outside_iff.mp off _ (.head _) other
  · exact outside_iff.mp off _ (.tail _ (.head _)) other
  · exact a₁.1 r (.tail _ (.tail _ mem)) x other hit
  · exact a₃.1 r mem x (part x other) hit

end BtcLean.Impl.ISA.RV64.Chain
