import BtcLean.Impl.ISA.RV64.Chain.HoldContext
import BtcLean.Impl.ISA.RV64.Chain.ProcessStop

/-!
  # btcd's ProcessBlock calls addOrphanBlock

  Checked claims:
  * `ProcessState.orphan`: the orphan pool gets the storage of the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {hs ms os : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word} {c : CoinState}
  {depth e k : Nat} {back x fl p : Word} {B : BtcLean.Block} {j : Nat} {bxs : List Word}
  {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {P : Orphans} {q : Nat → Word}
  {m : Memory} {post : State → Prop}

/-- The ranges of the block do not meet each other or the orphan pool. -/
private theorem ProcessState.order
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m) :
    (blockRanges x bxs []).Pairwise Apart ∧ (∀ r ∈ blockRanges x bxs [], Away r hs) ∧
      ∀ r ∈ blockRanges x bxs hs, Away r os := by
  obtain ⟨main, rfl, blocks, store, -, -, -⟩ := h
  have cell : ∀ r ∈ boxCells bxs ++ (hs ++ (ms ++ os)), Apart (x + 8#64, 64) r :=
    fun r mem y hit other => main.run.clear r (store.grants r mem).1 (x + 8#64, 64)
      (mem_ranges.mpr (.inr (.head _))) y other hit
  refine ⟨List.pairwise_cons.mpr ⟨fun r mem => cell r (by simp_all), by simpa using store.pairs⟩,
    List.forall_mem_cons.mpr ⟨fun r mem => cell r (by simp_all), fun r mem u at_ => store.away r
      (by simpa using mem) u (List.mem_append_left _ at_)⟩,
    List.forall_mem_cons.mpr ⟨fun r mem => cell r (by simp_all), fun r mem u at_ => ?_⟩⟩
  exact (List.mem_append.mp mem).elim (fun mem => store.away r mem u (List.mem_append_right _
    (List.mem_append_right _ at_))) fun mem => store.far r mem u (List.mem_append_right _ at_)

/-- The pool has the block, and the storage of the block belongs to the pool. -/
theorem ProcessState.orphan
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (orphans : OrphanLibrary G O H.b)
    (deep : O.deep ≤ depth) (frame : Owned G.p.readable G.p.writable 8 (H.sp, 216))
    (box : BlockBoxAt G S x B) (boxes : ∀ i < B.txs.val.length,
      bxs[i]? = some (S.data (S.data (x + 72#64) + BitVec.ofNat 64 (8 * i))))
    (none : P B.header.hash = .none) (a₀ : q 10 = H.b) (a₁ : q 11 = x)
    (link : (q 1).toNat % 2 = 0) (cheap : O.cost ≤ e)
    (next : ∀ ks os' P' q' heap, P' B.header.hash = some (x, B) →
      (∀ K e, P' K = some e → K = B.header.hash ∨ P K = some e) →
      ProcessStop G V C O S { H with kept := ks, base := heap } s t W c depth 0 back x fl ms os' f
        T k P' q' heap → Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨0x2de340#64, q, m⟩ post := by
  obtain ⟨pairs, clear, beside⟩ := h.order
  obtain ⟨main, rfl, blocks, store, caches, pool, code⟩ := h
  have run := main.run
  hold_facts
  have join {r : Word × Nat} (mem : r ∈ (boxCells bxs ++ hs ++ os) ++ ms) :
      r ∈ boxCells bxs ++ (hs ++ (ms ++ os)) := by
    simp only [List.mem_append] at mem ⊢
    tauto
  have wide : Covered [(q 2 + 8#64, 16)] (holdRanges H.i H.v ((x + 8#64, 64) :: processFrame H)) :=
    by rw [top]; region
  have cell : ∀ r ∈ [(q 2 + 8#64, 16)], Away r (blockRanges x bxs hs ++ os) :=
    List.forall_mem_singleton.mpr (List.forall_mem_cons.mpr ⟨by rw [top]; region, fun r mem y hit
      other => by
        obtain ⟨u, one, part⟩ := wide _ (.head _)
        exact run.clear r (store.grants r (join (List.mem_append_left _ mem))).1 u one y other
          (part y hit)⟩)
  have ready : Ready G S q H.base [(q 2 + 8#64, 16)] (blockRanges x bxs hs ++ os) O.deep O.cost :=
    run.now.ready .refl link top run.thread wide (fun r mem => by
      obtain ⟨u, one, part⟩ := wide r mem
      exact ⟨u, List.mem_append_left _ one, part⟩) (List.forall_mem_cons.mpr
        ⟨⟨_, List.mem_append_left _ (mem_ranges.mpr (.inr (.head _))), .refl⟩, fun r mem =>
          ⟨r, List.mem_append_right _ (store.grants r (join (List.mem_append_left _ mem))).1,
            .refl⟩⟩) deep cheap (separate_of (List.pairwise_singleton _ _) cell)
  have able : ∀ r ∈ blockRanges x bxs hs ++ os, Able G S r := List.forall_mem_cons.mpr
    ⟨(run.release.2.1).able _ (.head _), fun r mem =>
      (store.grants r (join (List.mem_append_left _ mem))).2.1⟩
  have call := orphans.add S q H.base x bxs hs os P B j ready able
    (by rw [top]; region) a₀ a₁ box (main.cells.same (fun _ _ => rfl) main.cells.height
      (List.nil_subset _) fun _ mem => nomatch mem) boxes caches pairs clear beside pool none
        code.orphans
  refine run.swap (z := (x + 8#64, 64)) (rs := [(q 2 + 8#64, 16)])
    (ws := boxCells bxs ++ hs ++ os) (ms := ms) lib coins
    (fun r mem => store.grants r (join mem)) store.old store.off
    (fun r mem => store.first r (join mem)) (fun r mem u at_ => ?_) (fun r mem u at_ =>
      (run.pool.away u at_ r (List.mem_append_right _ (store.grants r (join mem)).1)).symm)
    call (by rw [top]; region) cheap
    fun q' heap ⟨os', P', new, holds, here, others⟩ renew same spares frozen => ?_
  · rcases List.mem_append.mp mem with mem | mem
    · exact (List.mem_append.mp mem).elim (fun mem => store.away r mem u (List.mem_append_right _
        (List.mem_append_left _ at_))) fun mem => store.far r mem u (List.mem_append_left _ at_)
    · exact (store.apart u at_ r mem).symm
  · obtain ⟨run', grants, near, first⟩ := renew os' new
    have swap {r : Word × Nat} (mem : r ∈ ms ++ os') : r ∈ os' ++ ms := by
      simp only [List.mem_append] at mem ⊢
      tauto
    rw [top] at spares
    refine next _ os' P' q' heap here others ⟨run'.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩)
      (Nat.zero_le _), main.slots.same ?_ ?_ ?_ ?_ ?_, main.taken.same ?_,
      { blocks with
        index := run'.index
        coins := run'.coins
        nodes := lib.nodes_same blocks.nodes same },
      fun r mem => grants r (swap mem), fun r mem => first r (swap mem), fun r mem u at_ =>
        (near u at_ r (List.mem_append_left _ mem)).symm, holds, code.frozen frozen⟩
    all_goals region

end BtcLean.Impl.ISA.RV64.Chain
