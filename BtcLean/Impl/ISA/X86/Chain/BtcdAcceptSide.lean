import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderSite
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeView
import BtcLean.Impl.ISA.X86.Chain.AcceptSettled
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptLogs
import BtcLean.Impl.ISA.X86.Chain.BtcdViewNow
import BtcLean.Impl.ISA.X86.Chain.Go.Compare
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt

/-!
  # A side chain in btcd's maybeAcceptBlockHeader on x86-64

  Checked claims:
  * `leads_acceptSide`: a block whose chain does not have more work leaves the
    header chain as it is.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (Follows ForkAt HeaderStore)
open BtcLean.Impl.ISA.RV64.Go (ChainAt Constant Fresh Given HeaderSite IndexView hashKey)
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {P : HeaderChainParams} {u q : Nat → Word}
  {m m₀ : Memory} {i v p at_ fs t o j : Word} {s : HeaderStore} {T : Hash256 → List BlockHeader}
  {H : Hash256} {h : BlockHeader} {rs old : List (Word × Nat)} {cost e : Nat} {D : Finset Word}
  {f g : Flags}

set_option maxRecDepth 65536 in
/-- Both log lines of a side chain lead to the same return. -/
private theorem leads_sideReturn (parts : Linked G.p BtcdAcceptAMD64.image m)
    (run : AcceptRun G V P S rs cost m₀ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = ∅) (stays : ¬Follows T H h) :
    Settles G V P S rs cost m₀ old u f fs i v s D T H h 0x7a4d02#64 q g m := by
  obtain ⟨ready, mid, now, pool, fresh, spill, ⟨chain, header, flags, skip, previous, parent,
    node⟩, store⟩ := run
  delta acceptRanges at now pool ready
  unfold Settles
  xgo_resume 248
  xgo_run
  xgo_return
  exact ⟨s, H, fresh, store, rfl, rfl, .inr ⟨rfl, rfl, clean, .inr ⟨stays, rfl, rfl⟩⟩⟩

/-- A log line leads to this return. -/
private theorem leads_sideLine {c : Nat} {at_ : Word} (lib : IndexLibrary G V)
    (parts : Linked G.p BtcdAcceptAMD64.image m)
    (run : AcceptRun G V P S rs cost m₀ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = ∅) (stays : ¬Follows T H h) (cheap : c ≤ e)
    (line : AcceptRun G V P S rs cost m₀ old u i v p (s.node (hashKey h.hash)) s T H e q
      m → Leads G.p G.lib ⟨at_, q, g, m, fs⟩ (Arrived G 0x7a4d02#64 fs
        (u 4 + 18446744073709551360#64) 248 u m₀ m (logRanges u) c)) :
    Settles G V P S rs cost m₀ old u f fs i v s D T H h at_ q g m := by
  refine ((line run).frozen G.keep).bind fun t ⟨back, frozen⟩ => ?_
  dsimp only at frozen
  x_transport frozen
  replace run := run.behind lib back cheap
  obtain ⟨at_, base, -, -, -, -, -⟩ := back
  obtain ⟨_, q', g', heap, _⟩ := t
  dsimp only at at_ base
  subst at_ base
  exact leads_sideReturn parts run clean stays

set_option maxRecDepth 65536 in
/-- The chain of the block does not have more work than the header chain. -/
theorem leads_acceptSide (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (views : Linked G.p BtcdViewAMD64.image m) (parts : Linked G.p BtcdAcceptAMD64.image m)
    (types : BtcdTypes S)
    (four : Constant S btcdAMD64FourValuesTypeBase btcdAMD64FourValuesType)
    (logger : InfoLogger G S 0xfc67d0#64 t o j) (places : HeaderSite G.base S (u 0) i v)
    (head : HeaderAt G S (u 3) h)
    (run : AcceptRun G V P S rs cost m₀ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = ∅) (stays : ¬Follows T H h) (known : T h.hash ≠ [])
    (cheap : 6 * G.fee ≤ e) :
    Settles G V P S rs cost m₀ old u f fs i v s D T H h 0x7a4a16#64 q g m := by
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
  have mine := store.tree.chain h.hash
  xgo_resume 248
  xgo_run
  have last := fun m' stores => state.last (m' := m') places'.off' stores
  xgo_keep pool leads_forkNow (p := s.array) (cap := s.room) (a := T h.hash)
    (t := s.node (hashKey H)) (l := T H) views with q₁ heap ⟨⟨c, fork, place⟩, free'⟩
  · exact view.same (by region) (by region)
  · exact last _ (by region)
  have pos : c ≠ 0 := by
    rintro rfl
    have one := List.length_pos_iff.mpr known
    have two := List.length_pos_iff.mpr store.some
    exact fork.last 1 (by decide) one two (store.tree.same_root store.heads known store.some)
  have next := state.next (q' := q₁) lib (by xgo_midway) now pool bytes (by region) (by region)
    (by region) free' (by region) (by constructor <;> simp only [readMemory])
  have base := mine.drop (k := (T h.hash).length - c) (Nat.sub_le _ _)
  rw [← place] at base
  obtain ⟨y, l, eq⟩ := List.exists_cons_of_ne_nil (l := (T h.hash).drop ((T h.hash).length - c)) (by
    have := fork.le
    rw [ne_eq, List.drop_eq_nil_iff]
    omega)
  rw [eq] at base
  have shown : Shown (reads G.p) _ _ := base.1.shown
  have own := base.1.own
  clear pos fork place bytes
  xgo_run
  xgo_keep pool blocks.texts y.hash.bytes h.prevBlockHash.bytes with q₂ heap same
  · rw [y.hash.2]
  · rw [y.hash.2]
    decide
  · exact base.1.hash
  · exact head.previous
  · rw [y.hash.2, h.prevBlockHash.2]
  replace next := next.next (q' := q₂) lib (by xgo_midway) now pool bytes (by region) (by region)
    (by region) (by simp only [readMemory]) (by region)
    (by constructor <;> simp only [readMemory])
  have one : readLE heap (u 4 + 18446744073709551528#64) 8 = q₁ 0 := by simp only [readMemory]
  have two : readLE heap (u 4 + 18446744073709551520#64) 8 = q₁ 0 + 16#64 := by
    simp only [readMemory]
  have mine := next.store.tree.chain h.hash
  obtain ⟨x, l', eq'⟩ := List.exists_cons_of_ne_nil known
  rw [eq'] at mine
  have node := next.slots.node
  xgo_run
  by_cases extend : y.hash.bytes = h.prevBlockHash.bytes
  · rw [ite_eq_left extend] at same
    rw [ite_eq_right (by rw [same]; decide)]
    refine leads_sideLine lib parts (next.scratch lib (fun _ _ => rfl) (by xgo_midway)) clean stays
      (c := 6 * G.fee) (by omega) fun run => ?_
    exact leads_logFork rt parts types four logger run.ready run.mid (run.line (by omega)) mine
      base node one two
  · rw [ite_eq_right extend] at same
    rw [ite_eq_left (by rw [same])]
    refine leads_sideLine lib parts (next.scratch lib (fun _ _ => rfl) (by xgo_midway)) clean stays
      (c := 6 * G.fee) (by omega) fun run => ?_
    exact leads_logExtend rt parts types four logger run.ready run.mid (run.line (by omega)) mine
      base node one two

end BtcLean.Impl.ISA.X86.Chain
