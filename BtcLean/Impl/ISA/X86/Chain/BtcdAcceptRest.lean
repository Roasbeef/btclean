import BtcLean.Impl.ISA.X86.Chain.AcceptCalls
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptChoice
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptSide
import BtcLean.Impl.ISA.X86.Chain.Go.BigLibrary

/-!
  # The second part of btcd's maybeAcceptBlockHeader on x86-64

  Checked claims:
  * `leads_acceptCompare`: the function compares the total work of two chains.
    The header chain only changes if the new one has more work.
  * `leads_acceptChoice`: a block on top of the header chain becomes its tip
    without this comparison.
  * `leads_acceptRest`: the function saves the index first. An error of the
    database ends the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (Follows HeaderStore)
open BtcLean.Impl.ISA.RV64.Go (Constant Given HeaderSite IndexView hashKey orderWord_pos)
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {P : HeaderChainParams} {u q : Nat → Word}
  {m m₀ : Memory} {i v p at_ fs t o j j' d : Word} {s : HeaderStore}
  {T : Hash256 → List BlockHeader}
  {H : Hash256} {h : BlockHeader} {rs old : List (Word × Nat)} {cost e : Nat} {D : Finset Word}
  {f g : Flags}

set_option maxRecDepth 65536 in
/-- The block is not on top of the header chain. -/
theorem leads_acceptCompare (rt : Runtime G) (big : BigLibrary G) (blocks : BlockLibrary G)
    (copy : SliceCopy G) (lib : IndexLibrary G V)
    (views : Linked G.p BtcdViewAMD64.image m) (parts : Linked G.p BtcdAcceptAMD64.image m)
    (types : BtcdTypes S)
    (four : Constant S btcdAMD64FourValuesTypeBase btcdAMD64FourValuesType)
    (type : Constant S btcdAMD64NodePointerTypeBase btcdAMD64NodePointerType)
    (logger : InfoLogger G S 0xfc67d0#64 t o j) (places : HeaderSite G.base S (u 0) i v)
    (head : HeaderAt G S (u 3) h)
    (run : AcceptRun G V P S rs cost m₀ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = ∅) (other : h.prevBlockHash ≠ H) (known : T h.hash ≠ [])
    (short : (T h.hash).length + 1008 < 2 ^ 29)
    (cheap : 7 * G.fee + 2 * (8 * ((T h.hash).length + 1008)) ≤ e) :
    Settles G V P S rs cost m₀ old u f fs i v s D T H h 0x7a49e1#64 q g m := by
  have state := run
  have places' := places
  obtain ⟨ready, mid, now, pool, fresh, spill, ⟨chain, header, flags, skip, previous, parent,
    node⟩, store⟩ := run
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object', _, _⟩ := places
  have siteShown : Shown (reads G.p) _ _ := siteShown
  have object : Owned (reads G.p) (writes G.p) _ _ := object
  have object' : Owned (reads G.p) (writes G.p) _ _ := object'
  delta acceptRanges at now pool ready
  unfold Settles
  have array : Owned (reads G.p) (writes G.p) _ _ := store.array
  have view := store.view
  have free := store.free
  have last := fun m' stores => state.last (m' := m') places'.off' stores
  have mine := store.tree.chain h.hash
  have tip := store.tree.chain H
  obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil known
  obtain ⟨y, l', eq'⟩ := List.exists_cons_of_ne_nil store.some
  rw [eq] at mine
  rw [eq'] at tip
  obtain ⟨node₁, _, _, d₁, len₁, cap₁, sum₁⟩ := mine
  obtain ⟨node₂, _, _, d₂, len₂, cap₂, sum₂⟩ := tip
  rw [← eq] at sum₁
  rw [← eq'] at sum₂
  have shown₁ : Shown (reads G.p) _ _ := node₁.shown
  have own₁ := node₁.own
  have shown₂ : Shown (reads G.p) _ _ := node₂.shown
  have own₂ := node₂.own
  xgo_resume 248
  xgo_run
  xgo_keep pool leads_tipNow (p := s.array) (cap := s.room) (t := s.node (hashKey H)) (l := T H)
    views with q₁ heap ⟨place, free'⟩
  · exact view.same (by region) (by region)
  · exact last _ (by region)
  have next := state.next (q' := q₁) lib (by xgo_midway) now pool bytes (by region) (by region)
    (by region) free' (by region) (by constructor <;> simp only [readMemory])
  have still := now.world.still
  have value₁ := sum₁.value.same (same_still (fun _ _ => rfl) still sum₁.own)
    (same_still (fun _ _ => rfl) still sum₁.inner)
  have value₂ := sum₂.value.same (same_still (fun _ _ => rfl) still sum₂.own)
    (same_still (fun _ _ => rfl) still sum₂.inner)
  replace now := (((now.input sum₁.own).input sum₁.inner).input sum₂.own).input sum₂.inner
  replace pool := (((pool.input sum₁.own).input sum₁.inner).input sum₂.own).input sum₂.inner
  have own₃ := sum₁.own
  have own₄ := sum₁.inner
  have own₅ := sum₂.own
  have own₆ := sum₂.inner
  have skirts := now.skirts
  xgo_run
  xgo_keep pool big.cmp _ _ _ _ _ d₁ d₂ len₁ cap₁ len₂ cap₂ (chainWork (T h.hash))
    (chainWork (T H)) with q₂ heap order
  · exact sum₁.shown
  · exact sum₁.words
  · exact sum₂.shown
  · exact sum₂.words
  · exact value₁.same (by region) (by region)
  · exact value₂.same (by region) (by region)
  replace next := next.next (q' := q₂) lib (by xgo_midway) (now.less (by region) (by region)
    (by region) le_rfl le_rfl) (pool.less (by region)) bytes (by region) (by region) (by region)
    (by simp only [readMemory]) (by region) (by constructor <;> simp only [readMemory])
  xgo_run
  refine leads_branch (fun above => ?_) fun below => ?_
  · rw [orderWord_pos] at above
    exact leads_acceptSwitch rt copy lib views parts types four type logger places'
      (next.scratch lib (fun _ _ => rfl) (by xgo_midway)) clean (.inr (by exact_mod_cast above))
      known short cheap
  · rw [orderWord_pos] at below
    exact leads_acceptSide rt blocks lib views parts types four logger places' head
      (next.scratch lib (fun _ _ => rfl) (by xgo_midway)) clean
      (fun follows => follows.elim other fun more => below (by exact_mod_cast more)) known
      (by omega)

set_option maxRecDepth 65536 in
/-- The function compares the previous block of the header with the tip. -/
theorem leads_acceptChoice (rt : Runtime G) (big : BigLibrary G) (blocks : BlockLibrary G)
    (copy : SliceCopy G) (lib : IndexLibrary G V)
    (views : Linked G.p BtcdViewAMD64.image m) (parts : Linked G.p BtcdAcceptAMD64.image m)
    (types : BtcdTypes S) (logs : LogTypes S)
    (four : Constant S btcdAMD64FourValuesTypeBase btcdAMD64FourValuesType)
    (type : Constant S btcdAMD64NodePointerTypeBase btcdAMD64NodePointerType)
    (debug : Logger G S 0xfc67d0#64 t o j') (logger : InfoLogger G S 0xfc67d0#64 t o j)
    (places : HeaderSite G.base S (u 0) i v) (head : HeaderAt G S (u 3) h)
    (run : AcceptRun G V P S rs cost m₀ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = ∅) (known : T h.hash ≠ []) (short : (T h.hash).length + 1008 < 2 ^ 29)
    (cheap : 7 * G.fee + 2 * (8 * ((T h.hash).length + 1008)) ≤ e) :
    Settles G V P S rs cost m₀ old u f fs i v s D T H h 0x7a48f6#64 q g m := by
  have state := run
  have places' := places
  obtain ⟨ready, mid, now, pool, fresh, spill, ⟨chain, header, flags, skip, previous, parent,
    node⟩, store⟩ := run
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object', _, _⟩ := places
  have siteShown : Shown (reads G.p) _ _ := siteShown
  have object : Owned (reads G.p) (writes G.p) _ _ := object
  have object' : Owned (reads G.p) (writes G.p) _ _ := object'
  delta acceptRanges at now pool ready
  unfold Settles
  have array : Owned (reads G.p) (writes G.p) _ _ := store.array
  have view := store.view
  have free := store.free
  have last := fun m' stores => state.last (m' := m') places'.off' stores
  have tip := store.tree.chain H
  obtain ⟨y, l, eq⟩ := List.exists_cons_of_ne_nil store.some
  rw [eq] at tip
  have shown : Shown (reads G.p) _ _ := tip.1.shown
  have own := tip.1.own
  xgo_resume 248
  xgo_run
  xgo_keep pool leads_tipNow (p := s.array) (cap := s.room) (t := s.node (hashKey H)) (l := T H)
    views with q₁ heap ⟨place, free'⟩
  · exact view.same (by region) (by region)
  · exact last _ (by region)
  have next := state.next (q' := q₁) lib (by xgo_midway) now pool bytes (by region) (by region)
    (by region) free' (by region) (by constructor <;> simp only [readMemory])
  xgo_run
  xgo_keep pool blocks.texts h.prevBlockHash.bytes H.bytes with q₂ heap same
  · rw [h.prevBlockHash.2]
  · rw [h.prevBlockHash.2]
    decide
  · exact head.previous
  · simpa only [store.heads.hash H y l eq] using tip.1.hash
  · rw [H.2, h.prevBlockHash.2]
  replace next := next.next (q' := q₂) lib (by xgo_midway) now pool bytes (by region) (by region)
    (by region) (by simp only [readMemory]) (by region)
    (by constructor <;> simp only [readMemory])
  xgo_run
  by_cases direct : h.prevBlockHash = H
  · rw [ite_eq_left (congrArg _ direct)] at same
    rw [ite_eq_right (by rw [same]; decide)]
    exact leads_acceptDirect rt copy lib views parts types logs type debug places'
      (next.scratch lib (fun _ _ => rfl) (by xgo_midway)) clean (.inl direct) known short
      (by omega)
  · rw [ite_eq_right fun eq => direct (Subtype.ext eq)] at same
    rw [ite_eq_left (by rw [same])]
    exact leads_acceptCompare rt big blocks copy lib views parts types four type logger places'
      head (next.scratch lib (fun _ _ => rfl) (by xgo_midway)) clean direct known short cheap

set_option maxRecDepth 65536 in
/-- The function saves the index first. -/
theorem leads_acceptRest (rt : Runtime G) (big : BigLibrary G) (blocks : BlockLibrary G)
    (copy : SliceCopy G) (lib : IndexLibrary G V) (db : Database G V S i d)
    (locks : Linked G.p BtcdLockAMD64.image m) (indexes : Linked G.p BtcdIndexAMD64.image m)
    (views : Linked G.p BtcdViewAMD64.image m) (parts : Linked G.p BtcdAcceptAMD64.image m)
    (types : BtcdTypes S) (logs : LogTypes S)
    (four : Constant S btcdAMD64FourValuesTypeBase btcdAMD64FourValuesType)
    (type : Constant S btcdAMD64NodePointerTypeBase btcdAMD64NodePointerType)
    (closure : Constant S btcdAMD64FlushClosureTypeBase btcdAMD64FlushClosureType)
    (debug : Logger G S 0xfc67d0#64 t o j') (logger : InfoLogger G S 0xfc67d0#64 t o j)
    (places : HeaderSite G.base S (u 0) i v) (head : HeaderAt G S (u 3) h)
    (run : AcceptRun G V P S rs cost m₀ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (known : T h.hash ≠ []) (short : (T h.hash).length + 1008 < 2 ^ 29)
    (cheap : 10 * G.fee + 2 * (8 * ((T h.hash).length + 1008)) ≤ e) :
    Settles G V P S rs cost m₀ old u f fs i v s s.dirty T H h 0x7a48d9#64 q g m := by
  have places' := places
  obtain ⟨ready, mid, now, pool, fresh, spill, ⟨chain, header, flags, skip, previous, parent,
    node⟩, store⟩ := run
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object', _, _⟩ := places
  have siteShown : Shown (reads G.p) _ _ := siteShown
  have object : Owned (reads G.p) (writes G.p) _ _ := object
  have object' : Owned (reads G.p) (writes G.p) _ _ := object'
  have ready' := ready
  delta acceptRanges at now pool ready
  unfold Settles
  xgo_resume 248
  xgo_run
  refine leads_flushNow (i := i) rt lib db closure locks indexes now pool store.apart' ?_
    ?marks store.nodes_at ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?lock ?onward
  case marks =>
    simp only [readMemory]
    refine lib.marks_same store.marks fun s mem => pool.same (w := [(u 4 + 18446744073709551360#64,
      8)]) ?_ ?_ s (List.mem_append_right _ mem) <;> xgo_side
  case lock => exact store.lock.same (by region)
  case onward =>
    xgo_next q₁ heap ⟨lock, same, hs', K', pool, news, marks, apart', ends⟩
    have state : AcceptRun G V P S rs cost m₀ old u i v p (s.node (hashKey h.hash))
        { s with marks := hs', dirty := K' } T H (e - 3 * G.fee) q₁ heap := by
      have free := store.free
      refine ⟨ready', by xgo_midway, now, pool, List.forall_mem_cons.mpr
        ⟨(fresh _ (.head _)).last (now.held _ (by simp)), List.forall_mem_append.mpr
          ⟨fun r mem => (fresh r (.tail _ (List.mem_append_left _ mem))).last
            (pool.held r (List.mem_append_left _ mem)), fun r mem => (news r mem).trace fun o mem =>
              fresh o (.tail _ (List.mem_append_right _ mem))⟩⟩, spill,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      all_goals try simp only [readMemory]
      exact { store with
        lock := lock
        free := by simp only [readMemory]
        nodes := lib.nodes_same store.nodes same
        marks := marks
        dirty := fun a mem => store.dirty a (by
          rcases ends with ⟨_, rfl⟩ | ⟨_, rfl, _⟩
          · exact absurd mem (Finset.notMem_empty a)
          · exact mem)
        view := store.view.same (by region) (by region)
        apart := fun r mem => (pool.away r mem _ (by simp)).symm
        apart' := apart'
        off := List.forall_mem_cons.mpr ⟨store.off _ (.head _), List.forall_mem_append.mpr
          ⟨fun r mem => store.off r (.tail _ (List.mem_append_left _ mem)), fun r mem =>
            (news r mem).off now.first fun o mem =>
              store.off o (.tail _ (List.mem_append_right _ mem))⟩⟩ }
    xgo_run
    refine leads_branch (fun zero => ?_) fun some => ?_
    · obtain ⟨_, rfl⟩ := ends.resolve_right fun both => both.1 zero
      exact leads_acceptChoice rt big blocks copy lib views parts types logs four type debug
        logger places' head (s := { s with marks := hs', dirty := ∅ }) (e := e - 3 * G.fee)
        (state.scratch lib (fun _ _ => rfl) (by xgo_midway)) rfl known short (by omega)
    · obtain ⟨_, rfl, bit⟩ := ends.resolve_left fun both => some both.1
      have done := state.store
      have new := state.fresh
      xgo_run
      xgo_return
      exact ⟨_, H, new, done, rfl, rfl, .inl ⟨rfl, some, rfl, rfl, bit.2⟩⟩
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
