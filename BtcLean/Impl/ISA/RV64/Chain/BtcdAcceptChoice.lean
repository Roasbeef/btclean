import BtcLean.Impl.ISA.RV64.Chain.AcceptNext
import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptTip
import BtcLean.Impl.ISA.RV64.Chain.BtcdViewNow

/-!
  # The next header chain in btcd's maybeAcceptBlockHeader

  Checked claims:
  * `leads_acceptDirect`: a block on top of the header chain becomes its tip.
  * `leads_acceptSwitch`: so does a block whose chain has more work.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {P : HeaderChainParams} {u q : Nat → Word}
  {m m₀ : Memory} {i v p t o f : Word} {s : HeaderStore} {T : Hash256 → List BlockHeader}
  {H : Hash256} {h : BlockHeader} {rs old : List (Word × Nat)} {cost e : Nat} {D L : Finset Word}

set_option maxRecDepth 65536 in
/-- The block is on top of the header chain. -/
theorem leads_acceptDirect (rt : Runtime G) (copy : SliceCopy G) (lib : IndexLibrary G V)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (views : Linked G.p BtcdViewRV64.image m)
    (parts : Linked G.p AcceptPart.image m) (types : BtcdTypes S) (logs : LogTypes S)
    (type : Constant S btcdRV64NodePointerTypeBase btcdRV64NodePointerType)
    (logger : Logger G S 0xa87720#64 t o f) (places : HeaderSite G S (u 10) i v)
    (run : AcceptRun G V P S ⟨u 2, rs, cost, m₀⟩ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = L) (follows : Follows T H h) (known : T h.hash ≠ [])
    (short : (T h.hash).length + 1008 < 2 ^ 29)
    (cheap : 4 * G.fee + 2 * (8 * ((T h.hash).length + 1008)) ≤ e) :
    Settles G V P S m₀ rs cost old u i v s D L T H h 0x2dc502#64 q m := by
  have chain := run.store.tree.chain h.hash
  obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil known
  rw [eq] at chain
  have node := run.slots.node
  refine ((leads_logDirect rt jumps parts types logs logger (run.line (by omega)) run.rest.frame
    run.top run.thread chain ?_).frozen G.keep).bind fun t ⟨back, frozen⟩ => ?_
  · simpa only [BitVec.add_assoc, addLiterals] using node
  · dsimp only at frozen
    rv_transport frozen
    have at_ : t.pc = 0x2dc57a#64 := back.at_
    have next := run.behind lib back (by omega)
    obtain ⟨_, q', heap⟩ := t
    subst at_
    exact leads_acceptTip rt copy lib jumps views parts type places next clean follows known short
      (by omega) (.inl rfl)

set_option maxRecDepth 65536 in
/-- The chain of the block has more work than the header chain. -/
theorem leads_acceptSwitch (rt : Runtime G) (copy : SliceCopy G) (lib : IndexLibrary G V)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (views : Linked G.p BtcdViewRV64.image m)
    (parts : Linked G.p AcceptPart.image m) (types : BtcdTypes S)
    (four : Constant S btcdRV64FourValuesTypeBase btcdRV64FourValuesType)
    (type : Constant S btcdRV64NodePointerTypeBase btcdRV64NodePointerType)
    (logger : InfoLogger G S 0xa87720#64 t o f) (places : HeaderSite G S (u 10) i v)
    (run : AcceptRun G V P S ⟨u 2, rs, cost, m₀⟩ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = L) (follows : Follows T H h) (known : T h.hash ≠ [])
    (short : (T h.hash).length + 1008 < 2 ^ 29)
    (cheap : 7 * G.fee + 2 * (8 * ((T h.hash).length + 1008)) ≤ e) :
    Settles G V P S m₀ rs cost old u i v s D L T H h 0x2dc82e#64 q m := by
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
  go_run
  go_keep pool leads_tipNow (p := s.array) (cap := s.room) views with q₁ heap ⟨tip, free'⟩
  have next := state.next (q' := q₁) lib now pool bytes (by region) (by region) (by region) free'
    (by region) (by assumption) (by assumption) (by
      constructor <;> simp only [readMemory])
  clear now pool still skirts
  have chain := next.store.tree.chain h.hash
  have chain' := next.store.tree.chain H
  obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil known
  obtain ⟨y, l', eq'⟩ := List.exists_cons_of_ne_nil store.some
  rw [eq] at chain
  rw [eq'] at chain'
  have now := next.now
  have still := now.world.still
  go_run 12
  have final := next.scratch (m' := Btcd.RiscV.storeLE 8 heap (u 2 + 18446744073709551496#64)
    (s.node (hashKey H))) (q' := q₁) lib (by region) rfl rfl
  have node := final.slots.node
  refine ((leads_logSwitch (c := s.node (hashKey H)) rt jumps parts types four logger
    (final.line (by omega)) final.rest.frame final.top final.thread chain chain' ?_ ?_).frozen
      G.keep).bind fun t ⟨back, frozen⟩ => ?_
  · simpa only [BitVec.add_assoc, addLiterals] using node
  · simp only [BitVec.add_assoc, addLiterals, readMemory]
  · dsimp only at frozen
    rv_transport frozen
    have at_ : t.pc = 0x2dc962#64 := back.at_
    replace final := final.behind lib back (by omega)
    obtain ⟨_, q', heap⟩ := t
    subst at_
    exact leads_acceptTip rt copy lib jumps views parts type site final clean follows known short
      (by omega) (.inr rfl)

end BtcLean.Impl.ISA.RV64.Chain
