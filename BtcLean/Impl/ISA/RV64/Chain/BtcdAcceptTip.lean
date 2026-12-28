import BtcLean.Impl.ISA.RV64.Chain.AcceptParts
import BtcLean.Impl.ISA.RV64.Chain.AcceptRun
import BtcLean.Impl.ISA.RV64.Chain.AcceptSettled
import BtcLean.Impl.ISA.RV64.Chain.BtcdViewFill
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderSite
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.RV64.Chain.HeadersMore

/-!
  # The new tip in btcd's maybeAcceptBlockHeader

  Checked claims:
  * `leads_acceptTip`: the function sets the tip of the header chain to the new
    block and returns true.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {P : HeaderChainParams} {u q : Nat → Word}
  {m m₀ : Memory} {i v p at_ : Word} {s : HeaderStore} {T : Hash256 → List BlockHeader}
  {H : Hash256} {h : BlockHeader} {rs old : List (Word × Nat)} {cost e : Nat} {D L : Finset Word}

set_option maxRecDepth 65536 in
/-- Two parts of the function end with this call. -/
theorem leads_acceptTip (rt : Runtime G) (copy : SliceCopy G) (lib : IndexLibrary G V)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (views : Linked G.p BtcdViewRV64.image m)
    (parts : Linked G.p AcceptPart.image m)
    (type : Constant S btcdRV64NodePointerTypeBase btcdRV64NodePointerType)
    (places : HeaderSite G S (u 10) i v)
    (run : AcceptRun G V P S ⟨u 2, rs, cost, m₀⟩ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = L) (follows : Follows T H h) (known : T h.hash ≠ [])
    (short : (T h.hash).length + 1008 < 2 ^ 29)
    (cheap : G.fee + 2 * (8 * ((T h.hash).length + 1008)) ≤ e)
    (place : at_ = 0x2dc57a#64 ∨ at_ = 0x2dc962#64) :
    Settles G V P S m₀ rs cost old u i v s D L T H h at_ q m := by
  obtain ⟨now, pool, fresh, rest, top, thread, ⟨back, chain, header, flags, skip, previous, parent,
    node⟩, store⟩ := run
  obtain ⟨link, thread', frame, spill, away, away₁, away₂, away₃, away₄, away₅⟩ := rest
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := places
  delta acceptRanges at now pool away
  unfold Settles
  have still := now.world.still
  have skirts := now.skirts
  have few := store.few
  have array := store.array
  have view := store.view
  have free := store.free
  rcases place with rfl | rfl
  all_goals
    go_run
    have before := now.live
    have ground := now.world
    have live := pool.live
    go_keep pool leads_viewSetTip rt copy jumps views type (p := s.array)
      (cap := s.room) (l := T h.hash) with q₁ heap
      ⟨p', cap', view', few', array', grown, free'⟩
    · exact store.tree.chain h.hash
    go_run
    go_return
    refine ⟨{ s with array := p', room := cap' }, h.hash, ?_, ⟨?_, ?_, store.pointer, ?_, ?_,
      store.dirty, store.tree, store.heads, view', known, few', array', ?_, store.apart',
      List.forall_mem_cons.mpr ⟨grown.off ground fun o mem => List.mem_singleton.mp mem ▸
        store.off _ (.head _), fun r mem => store.off r (.tail _ mem)⟩⟩, rfl, rfl, .inr
      ⟨rfl, rfl, clean, .inl ⟨follows, rfl, rfl⟩⟩⟩
    · refine List.forall_mem_cons.mpr ⟨grown.chain (fun o mem => ?_) before, fun r mem =>
        (fresh r (.tail _ mem)).last (pool.held r mem)⟩
      obtain rfl := List.mem_singleton.mp mem
      exact fresh _ (.head _)
    · exact store.lock.same (by region)
    · exact free'
    · exact lib.nodes_same store.nodes fun r mem => bytes r (List.mem_append_left _ mem)
    · simp only [readMemory]
      exact lib.marks_same store.marks fun r mem => bytes r (List.mem_append_right _ mem)
    · intro r mem x hit other
      obtain ⟨o, one, both⟩ := (grown x hit).2.2.2 (live r mem x other)
      obtain rfl := List.mem_singleton.mp one
      exact store.apart r mem x both other

end BtcLean.Impl.ISA.RV64.Chain
