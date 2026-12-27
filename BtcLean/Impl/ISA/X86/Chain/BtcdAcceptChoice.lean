import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptLogs
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptTip
import BtcLean.Impl.ISA.X86.Chain.BtcdViewNow

/-!
  # The next header chain in btcd's maybeAcceptBlockHeader on x86-64

  Checked claims:
  * `leads_acceptDirect`: a block on top of the header chain becomes its tip.
  * `leads_acceptSwitch`: so does a block whose chain has more work.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (Follows HeaderStore)
open BtcLean.Impl.ISA.RV64.Go (Constant Given HeaderSite IndexView hashKey)
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {P : HeaderChainParams} {u q : Nat → Word}
  {m m₀ : Memory} {i v p at_ fs t o j : Word} {s : HeaderStore} {T : Hash256 → List BlockHeader}
  {H : Hash256} {h : BlockHeader} {rs old : List (Word × Nat)} {cost e : Nat} {D : Finset Word}
  {f g : Flags}

set_option maxRecDepth 65536 in
/-- The block is on top of the header chain. -/
theorem leads_acceptDirect (rt : Runtime G) (copy : SliceCopy G) (lib : IndexLibrary G V)
    (views : Linked G.p BtcdViewAMD64.image m) (parts : Linked G.p BtcdAcceptAMD64.image m)
    (types : BtcdTypes S) (logs : LogTypes S)
    (type : Constant S btcdAMD64NodePointerTypeBase btcdAMD64NodePointerType)
    (logger : Logger G S 0xfb1620#64 t o j) (places : HeaderSite G.base S (u 0) i v)
    (run : AcceptRun G V P S rs cost m₀ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = ∅) (follows : Follows T H h) (known : T h.hash ≠ [])
    (short : (T h.hash).length + 1008 < 2 ^ 29)
    (cheap : 4 * G.fee + 2 * (8 * ((T h.hash).length + 1008)) ≤ e) :
    Settles G V P S rs cost m₀ old u f fs i v s D T H h 0x7a190d#64 q g m := by
  have chain := run.store.tree.chain h.hash
  obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil known
  rw [eq] at chain
  refine ((leads_logDirect rt parts types logs logger run.ready run.mid (run.line (by omega)) chain
    run.slots.node).frozen G.keep).bind fun t ⟨back, frozen⟩ => ?_
  dsimp only at frozen
  x_transport frozen
  have next := run.behind lib back (by omega)
  obtain ⟨at_, base, -, -, -, -, -⟩ := back
  obtain ⟨_, q', g', heap, _⟩ := t
  dsimp only at at_ base
  subst at_ base
  exact leads_acceptTip rt copy lib views parts type places next clean follows known short
    (by omega) (.inl rfl)

set_option maxRecDepth 65536 in
/-- The chain of the block has more work than the header chain. -/
theorem leads_acceptSwitch (rt : Runtime G) (copy : SliceCopy G) (lib : IndexLibrary G V)
    (views : Linked G.p BtcdViewAMD64.image m) (parts : Linked G.p BtcdAcceptAMD64.image m)
    (types : BtcdTypes S)
    (four : Constant S btcdAMD64FourValuesTypeBase btcdAMD64FourValuesType)
    (type : Constant S btcdAMD64NodePointerTypeBase btcdAMD64NodePointerType)
    (logger : InfoLogger G S 0xfb1620#64 t o j) (places : HeaderSite G.base S (u 0) i v)
    (run : AcceptRun G V P S rs cost m₀ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = ∅) (follows : Follows T H h) (known : T h.hash ≠ [])
    (short : (T h.hash).length + 1008 < 2 ^ 29)
    (cheap : 7 * G.fee + 2 * (8 * ((T h.hash).length + 1008)) ≤ e) :
    Settles G V P S rs cost m₀ old u f fs i v s D T H h 0x7a1cf1#64 q g m := by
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
  xgo_resume 248
  xgo_run
  xgo_keep pool leads_tipNow (p := s.array) (cap := s.room) (t := s.node (hashKey H)) (l := T H)
    views with q₁ heap ⟨tip, free'⟩
  · exact view.same (by region) (by region)
  · exact last _ (by region)
  have next := state.next (q' := q₁) lib (by xgo_midway) now pool bytes (by region) (by region)
    (by region) free' (by region) (by constructor <;> simp only [readMemory])
  have chain := next.store.tree.chain h.hash
  have chain' := next.store.tree.chain H
  obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil known
  obtain ⟨y, l', eq'⟩ := List.exists_cons_of_ne_nil store.some
  rw [eq] at chain
  rw [eq'] at chain'
  xgo_run 1674
  have final := next.scratch (m' := Btcd.RiscV.storeLE 8 heap (u 4 + 18446744073709551488#64)
    (s.node (hashKey H))) (q' := q₁) lib (by region) (by xgo_midway)
  clear next now pool
  refine ((leads_logSwitch (c := s.node (hashKey H)) rt parts types four logger final.ready
    final.mid (final.line (by omega)) chain chain' final.slots.node ?_).frozen
      G.keep).bind fun t ⟨back, frozen⟩ => ?_
  · simp only [readMemory]
  dsimp only at frozen
  x_transport frozen
  replace final := final.behind lib back (by omega)
  obtain ⟨at_, base, -, -, -, -, -⟩ := back
  obtain ⟨_, q', g', heap, _⟩ := t
  dsimp only at at_ base
  subst at_ base
  exact leads_acceptTip rt copy lib views parts type places' final clean follows known short
    (by omega) (.inr rfl)

end BtcLean.Impl.ISA.X86.Chain
