import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderSite
import BtcLean.Impl.ISA.RV64.Chain.HeadersMore
import BtcLean.Impl.ISA.X86.Chain.AcceptRun
import BtcLean.Impl.ISA.X86.Chain.AcceptSettled
import BtcLean.Impl.ISA.X86.Chain.BtcdViewFill

/-!
  # The new tip in btcd's maybeAcceptBlockHeader on x86-64

  Checked claims:
  * `leads_acceptTip`: the function sets the tip of the header chain to the new
    block and returns true.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (Follows HeaderStore)
open BtcLean.Impl.ISA.RV64.Go (Constant Given HeaderSite IndexView hashKey)
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {P : HeaderChainParams} {u q : Nat → Word}
  {m m₀ : Memory} {i v p at_ fs : Word} {s : HeaderStore} {T : Hash256 → List BlockHeader}
  {H : Hash256} {h : BlockHeader} {rs old : List (Word × Nat)} {cost e : Nat} {D : Finset Word}
  {f g : Flags}

set_option maxRecDepth 65536 in
/-- Two parts of the function end with this call. -/
theorem leads_acceptTip (rt : Runtime G) (copy : SliceCopy G) (lib : IndexLibrary G V)
    (views : Linked G.p BtcdViewAMD64.image m) (parts : Linked G.p BtcdAcceptAMD64.image m)
    (type : Constant S btcdAMD64NodePointerTypeBase btcdAMD64NodePointerType)
    (places : HeaderSite G.base S (u 0) i v)
    (run : AcceptRun G V P S rs cost m₀ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = ∅) (follows : Follows T H h) (known : T h.hash ≠ [])
    (short : (T h.hash).length + 1008 < 2 ^ 29)
    (cheap : G.fee + 2 * (8 * ((T h.hash).length + 1008)) ≤ e)
    (place : at_ = 0x7a1992#64 ∨ at_ = 0x7a1e58#64) :
    Settles G V P S rs cost m₀ old u f fs i v s D T H h at_ q g m := by
  obtain ⟨ready, mid, now, pool, fresh, spill, ⟨chain, header, flags, skip, previous, parent,
    node⟩, store⟩ := run
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object', _, _⟩ := places
  have siteShown : Shown (reads G.p) _ _ := siteShown
  have object : Owned (reads G.p) (writes G.p) _ _ := object
  have object' : Owned (reads G.p) (writes G.p) _ _ := object'
  delta acceptRanges at now pool ready
  unfold Settles
  have few := store.few
  have array : Owned (reads G.p) (writes G.p) _ _ := store.array
  have view := store.view
  have free := store.free
  have live := fun m' stores => (pool.stores (m' := m') now.able stores).live
  have was := fun m' stores => now.stores (m' := m') stores
  rcases place with rfl | rfl
  all_goals
    xgo_resume 248
    xgo_run
    xgo_keep pool leads_viewSetTip rt copy views type (p := s.array)
      (cap := s.room) (l := T h.hash) (t₀ := s.node (hashKey H)) (l₀ := T H) with q₁ heap
      ⟨p', cap', view', few', array', grown, free'⟩
    · exact view.same (by region) (by region)
    · exact store.tree.chain h.hash
    xgo_run
    xgo_return
    refine ⟨{ s with array := p', room := cap' }, h.hash, ?_, ⟨?_, ?_, store.pointer, ?_, ?_,
      store.dirty, store.tree, store.heads, view', known, few', array', ?_, store.apart',
      List.forall_mem_cons.mpr ⟨grown.off (was _ (by region)).world fun o mem =>
        List.mem_singleton.mp mem ▸ store.off _ (.head _),
        fun r mem => store.off r (.tail _ mem)⟩⟩, rfl, rfl, .inr
      ⟨rfl, rfl, clean, .inl ⟨follows, rfl, rfl⟩⟩⟩
    · refine List.forall_mem_cons.mpr ⟨grown.chain (fun o mem => ?_)
        (was _ (by region)).live, fun r mem =>
        (fresh r (.tail _ mem)).last (pool.held r mem)⟩
      obtain rfl := List.mem_singleton.mp mem
      exact (fresh _ (.head _)).last ((was _ (by region)).held _ (by simp))
    · exact store.lock.same (by region)
    · exact free'
    · exact lib.nodes_same store.nodes fun r mem => bytes r (List.mem_append_left _ mem)
    · simp only [readMemory]
      exact lib.marks_same store.marks fun r mem => bytes r (List.mem_append_right _ mem)
    · intro r mem x hit other
      obtain ⟨o, one, both⟩ := (grown x hit).2.2.2 (live _ (by region) r mem x other)
      obtain rfl := List.mem_singleton.mp one
      exact store.apart r mem x both other

end BtcLean.Impl.ISA.X86.Chain
