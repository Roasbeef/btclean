import BtcLean.Impl.ISA.RV64.Chain.AcceptCalls
import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptChoice
import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptSide
import BtcLean.Impl.ISA.RV64.Chain.Go.BigLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.OrderWord

/-!
  # The second part of btcd's maybeAcceptBlockHeader

  Checked claims:
  * `leads_acceptCompare`: the function compares the total work of two chains.
    The header chain only changes if the new one has more work.
  * `leads_acceptChoice`: a block on top of the header chain becomes its tip
    without this comparison.
  * `leads_acceptRest`: the function saves the index first. An error of the
    database ends the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {P : HeaderChainParams} {u q : Nat → Word}
  {m m₀ : Memory} {i v p t o f g d : Word} {s : HeaderStore} {T : Hash256 → List BlockHeader}
  {H : Hash256} {h : BlockHeader} {rs old : List (Word × Nat)} {cost e : Nat} {D L : Finset Word}

set_option maxRecDepth 65536 in
/-- The block is not on top of the header chain. -/
theorem leads_acceptCompare (rt : Runtime G) (big : BigLibrary G) (blocks : BlockLibrary G)
    (copy : SliceCopy G) (lib : IndexLibrary G V)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (views : Linked G.p BtcdViewRV64.image m)
    (parts : Linked G.p AcceptPart.image m) (types : BtcdTypes S)
    (four : Constant S btcdRV64FourValuesTypeBase btcdRV64FourValuesType)
    (type : Constant S btcdRV64NodePointerTypeBase btcdRV64NodePointerType)
    (logger : InfoLogger G S 0xa87720#64 t o f) (places : HeaderSite G S (u 10) i v)
    (head : HeaderAt G S (u 11) h)
    (run : AcceptRun G V P S ⟨u 2, rs, cost, m₀⟩ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = L) (other : h.prevBlockHash ≠ H) (known : T h.hash ≠ [])
    (short : (T h.hash).length + 1008 < 2 ^ 29)
    (cheap : 7 * G.fee + 2 * (8 * ((T h.hash).length + 1008)) ≤ e) :
    Settles G V P S m₀ rs cost old u i v s D L T H h 0x2dc596#64 q m := by
  have state := run
  have last := run.last places.off'
  have site := places
  obtain ⟨now, pool, fresh, rest, top, thread, ⟨back, chain, header, flags, skip, previous, parent,
    node⟩, store⟩ := run
  obtain ⟨link, thread', frame, spill, away, away₁, away₂, away₃, away₄, away₅⟩ := rest
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object', _, _⟩ := places
  delta acceptRanges at now pool away
  unfold Settles
  have still := now.world.still
  have skirts := now.skirts
  have array := store.array
  have view := store.view
  have free := store.free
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
  have shown₁ := node₁.shown
  have own₁ := node₁.own
  have shown₂ := node₂.shown
  have own₂ := node₂.own
  go_run
  go_keep pool leads_tipNow (p := s.array) (cap := s.room) views with q₁ heap ⟨place, free'⟩
  have next := state.next (q' := q₁) lib now pool bytes (by region) (by region) (by region) free'
    (by region) (by assumption) (by assumption) (by
      constructor <;> simp only [readMemory])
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
  go_run
  go_keep pool big.cmp _ _ _ d₁ d₂ len₁ cap₁ len₂ cap₂ (chainWork (T h.hash)) (chainWork (T H)) with
    q₂ heap order
  · exact sum₁.shown
  · exact sum₁.words
  · exact sum₂.shown
  · exact sum₂.words
  replace next := next.next (q' := q₂) lib (now.less (by region) (by region) (by region) le_rfl
    le_rfl) (pool.less (by region)) bytes (by region) (by region) (by region)
    (by simp only [readMemory]) (by region) (by assumption) (by assumption) (by
      constructor <;> simp only [readMemory])
  have more := (orderWord_pos (chainWork (T h.hash)) (chainWork (T H)))
  go_run
  by_cases above : chainWork (T H) < chainWork (T h.hash)
  · rw [ite_eq_left (more.mpr (by exact_mod_cast above))]
    exact leads_acceptSwitch rt copy lib jumps views parts types four type logger site next clean
      (.inr above) known short cheap
  · rw [ite_eq_right (more.not.mpr (by exact_mod_cast above))]
    exact leads_acceptSide rt blocks lib jumps views parts types four logger site head next clean
      (fun follows => follows.elim other above) known (by omega)

set_option maxRecDepth 65536 in
/-- The function compares the previous block of the header with the tip. -/
theorem leads_acceptChoice (rt : Runtime G) (big : BigLibrary G) (blocks : BlockLibrary G)
    (copy : SliceCopy G) (lib : IndexLibrary G V)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (views : Linked G.p BtcdViewRV64.image m)
    (parts : Linked G.p AcceptPart.image m) (types : BtcdTypes S) (logs : LogTypes S)
    (four : Constant S btcdRV64FourValuesTypeBase btcdRV64FourValuesType)
    (type : Constant S btcdRV64NodePointerTypeBase btcdRV64NodePointerType)
    (debug : Logger G S 0xa87720#64 t o g) (logger : InfoLogger G S 0xa87720#64 t o f)
    (places : HeaderSite G S (u 10) i v) (head : HeaderAt G S (u 11) h)
    (run : AcceptRun G V P S ⟨u 2, rs, cost, m₀⟩ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = L) (known : T h.hash ≠ []) (short : (T h.hash).length + 1008 < 2 ^ 29)
    (cheap : 7 * G.fee + 2 * (8 * ((T h.hash).length + 1008)) ≤ e) :
    Settles G V P S m₀ rs cost old u i v s D L T H h 0x2dc4de#64 q m := by
  have state := run
  have last := run.last places.off'
  have site := places
  obtain ⟨now, pool, fresh, rest, top, thread, ⟨back, chain, header, flags, skip, previous, parent,
    node⟩, store⟩ := run
  obtain ⟨link, thread', frame, spill, away, away₁, away₂, away₃, away₄, away₅⟩ := rest
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object', _, _⟩ := places
  delta acceptRanges at now pool away
  unfold Settles
  have still := now.world.still
  have skirts := now.skirts
  have array := store.array
  have view := store.view
  have free := store.free
  have tip := store.tree.chain H
  obtain ⟨y, l, eq⟩ := List.exists_cons_of_ne_nil store.some
  rw [eq] at tip
  have shown := tip.1.shown
  have own := tip.1.own
  go_run
  go_keep pool leads_tipNow (p := s.array) (cap := s.room) views with q₁ heap ⟨place, free'⟩
  have next := state.next (q' := q₁) lib now pool bytes (by region) (by region) (by region) free'
    (by region) (by assumption) (by assumption) (by
      constructor <;> simp only [readMemory])
  go_run
  go_keep pool blocks.texts h.prevBlockHash.bytes H.bytes with q₂ heap same
  · rw [h.prevBlockHash.2]
  · rw [h.prevBlockHash.2]
    decide
  · exact head.previous
  · simpa only [store.heads.hash H y l eq] using tip.1.hash
  · rw [H.2, h.prevBlockHash.2]
  replace next := next.next (q' := q₂) lib now pool bytes (by region) (by region) (by region)
    (by simp only [readMemory]) (by region) (by assumption) (by assumption) (by
      constructor <;> simp only [readMemory])
  go_run
  by_cases direct : h.prevBlockHash = H
  · rw [ite_eq_left (congrArg _ direct), ite_eq_right (by decide)]
    exact leads_acceptDirect rt copy lib jumps views parts types logs type debug site
      (next.scratch (q' := Btcd.RiscV.put q₂ 5 (1#64 &&& 255#64)) lib (fun _ _ => rfl) rfl rfl)
      clean (.inl direct) known short (by omega)
  · rw [ite_eq_right fun eq => direct (Subtype.ext eq), ite_eq_left (by decide)]
    exact leads_acceptCompare rt big blocks copy lib jumps views parts types four type logger site
      head (next.scratch (q' := Btcd.RiscV.put q₂ 5 (0#64 &&& 255#64)) lib (fun _ _ => rfl) rfl rfl)
      clean direct known short cheap

set_option maxRecDepth 65536 in
/-- The function saves the index first. -/
theorem leads_acceptRest (rt : Runtime G) (big : BigLibrary G) (blocks : BlockLibrary G)
    (copy : SliceCopy G) (lib : IndexLibrary G V) (db : Database G V S i d)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (indexes : Linked G.p BtcdIndexRV64.image m) (views : Linked G.p BtcdViewRV64.image m)
    (parts : Linked G.p AcceptPart.image m) (types : BtcdTypes S) (logs : LogTypes S)
    (four : Constant S btcdRV64FourValuesTypeBase btcdRV64FourValuesType)
    (type : Constant S btcdRV64NodePointerTypeBase btcdRV64NodePointerType)
    (closure : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (debug : Logger G S 0xa87720#64 t o g) (logger : InfoLogger G S 0xa87720#64 t o f)
    (places : HeaderSite G S (u 10) i v) (head : HeaderAt G S (u 11) h)
    (run : AcceptRun G V P S ⟨u 2, rs, cost, m₀⟩ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (known : T h.hash ≠ []) (short : (T h.hash).length + 1008 < 2 ^ 29)
    (cheap : 10 * G.fee + 2 * (8 * ((T h.hash).length + 1008)) ≤ e) :
    Settles G V P S m₀ rs cost old u i v s s.dirty ∅ T H h 0x2dc4cc#64 q m := by
  have state := run
  have site := places
  obtain ⟨now, pool, fresh, rest, top, thread, ⟨back, chain, header, flags, skip, previous, parent,
    node⟩, store⟩ := run
  have rest' := rest
  obtain ⟨link, thread', frame, spill, away, away₁, away₂, away₃, away₄, away₅⟩ := rest
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object', _, _⟩ := places
  delta acceptRanges at now pool away
  unfold Settles
  have still := now.world.still
  have skirts := now.skirts
  go_run
  refine leads_flushNow (i := i) rt lib db closure jumps locks indexes now pool store.apart' ?_
    store.marks store.nodes_at .refl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ store.lock ?_
  all_goals try go_side
  clear now still skirts
  intro q₁ heap top thread was now still spares
    ⟨lock, same, hs', K', pool, news, marks, apart', ends⟩ frozen
  rv_transport frozen
  go_new
  have skirts := now.skirts
  have back' := pool.held
  replace state : AcceptRun G V P S ⟨u 2, rs, cost, m₀⟩ old u i v p (s.node (hashKey h.hash))
      { s with marks := hs', dirty := K' } T H (e - 3 * G.fee) q₁ heap := by
    have free := store.free
    refine ⟨now, pool, List.forall_mem_cons.mpr ⟨(fresh _ (.head _)).last (now.held _ (by simp)),
      List.forall_mem_append.mpr ⟨fun r mem => (fresh r (.tail _ (List.mem_append_left _ mem))).last
        (pool.held r (List.mem_append_left _ mem)), fun r mem => (news r mem).trace fun o mem =>
          fresh o (.tail _ (List.mem_append_right _ mem))⟩⟩, rest', top, thread,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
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
  go_run
  rcases ends with ⟨zero, rfl⟩ | ⟨some, rfl, bit⟩
  · rw [ite_eq_left zero]
    have slot := state.slots.node
    go_run 18
    have next := state.resave (q' := Btcd.RiscV.put q₁ 10 (s.node (hashKey h.hash))) lib rfl rfl
    exact leads_acceptChoice rt big blocks copy lib jumps views parts types logs four type debug
      logger site head (s := { s with marks := hs', dirty := ∅ })
      (e := e - 3 * G.fee) next rfl known short (by omega)
  · rw [ite_eq_right some]
    go_run
    have done := state.store
    have new := state.fresh
    go_return
    exact ⟨_, H, new, done, rfl, rfl, .inl ⟨rfl, some, rfl, rfl, bit.2⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
