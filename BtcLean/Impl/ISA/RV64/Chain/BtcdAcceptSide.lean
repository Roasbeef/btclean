import BtcLean.Impl.ISA.RV64.Chain.AcceptNext
import BtcLean.Impl.ISA.RV64.Chain.AcceptSettled
import BtcLean.Impl.ISA.RV64.Chain.BtcdViewNow
import BtcLean.Impl.ISA.RV64.Chain.Go.Compare
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderSite
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeView

/-!
  # A side chain in btcd's maybeAcceptBlockHeader

  Checked claims:
  * `leads_acceptSide`: a block whose chain does not have more work leaves the
    header chain as it is.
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
/-- Both log lines of a side chain lead to the same return. -/
private theorem leads_sideReturn (parts : Linked G.p AcceptPart.image m)
    (run : AcceptRun G V P S ⟨u 2, rs, cost, m₀⟩ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = L) (stays : ¬Follows T H h) :
    Settles G V P S m₀ rs cost old u i v s D L T H h 0x2dc81e#64 q m := by
  obtain ⟨now, pool, fresh, rest, top, thread, ⟨back, chain, header, flags, skip, previous, parent,
    node⟩, store⟩ := run
  obtain ⟨link, thread', frame, spill, away, away₁, away₂, away₃, away₄, away₅⟩ := rest
  delta acceptRanges at now pool away
  unfold Settles
  go_run
  go_return
  exact ⟨s, H, fresh, store, rfl, rfl, .inr ⟨rfl, rfl, clean, .inr ⟨stays, rfl, rfl⟩⟩⟩

/-- A log line leads to this return. -/
private theorem leads_sideLine {c : Nat} {at_ : Word} (lib : IndexLibrary G V)
    (parts : Linked G.p AcceptPart.image m)
    (run : AcceptRun G V P S ⟨u 2, rs, cost, m₀⟩ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = L) (stays : ¬Follows T H h) (cheap : c ≤ e)
    (line : AcceptRun G V P S ⟨u 2, rs, cost, m₀⟩ old u i v p (s.node (hashKey h.hash)) s T H e q
      m → Leads G.p G.lib ⟨at_, q, m⟩ (Reached G 0x2dc81e#64 (u 2 + 18446744073709551368#64) m
        (logRanges (u 2 + 18446744073709551368#64)) c fun _ _ => True)) :
    Settles G V P S m₀ rs cost old u i v s D L T H h at_ q m := by
  refine ((line run).frozen G.keep).bind fun t ⟨back, frozen⟩ => ?_
  dsimp only at frozen
  rv_transport frozen
  have at_ : t.pc = 0x2dc81e#64 := back.at_
  replace run := run.behind lib back cheap
  obtain ⟨_, q', heap⟩ := t
  subst at_
  exact leads_sideReturn parts run clean stays

set_option maxRecDepth 65536 in
/-- The chain of the block does not have more work than the header chain. -/
theorem leads_acceptSide (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (views : Linked G.p BtcdViewRV64.image m)
    (parts : Linked G.p AcceptPart.image m) (types : BtcdTypes S)
    (four : Constant S btcdRV64FourValuesTypeBase btcdRV64FourValuesType)
    (logger : InfoLogger G S 0xa87720#64 t o f) (places : HeaderSite G S (u 10) i v)
    (head : HeaderAt G S (u 11) h)
    (run : AcceptRun G V P S ⟨u 2, rs, cost, m₀⟩ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (clean : s.dirty = L) (stays : ¬Follows T H h) (known : T h.hash ≠ [])
    (cheap : 6 * G.fee ≤ e) :
    Settles G V P S m₀ rs cost old u i v s D L T H h 0x2dc5b2#64 q m := by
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
  go_run
  go_keep pool leads_forkNow (p := s.array) (cap := s.room) (a := T h.hash) views with q₁ heap
    ⟨⟨c, fork, place⟩, free'⟩
  have pos : c ≠ 0 := by
    rintro rfl
    have one := List.length_pos_iff.mpr known
    have two := List.length_pos_iff.mpr store.some
    exact fork.last 1 (by decide) one two (store.tree.same_root store.heads known store.some)
  have next := state.next (q' := q₁) lib now pool bytes (by region) (by region) (by region) free'
    (by region) (by assumption) (by assumption) (by
      constructor <;> simp only [readMemory])
  have base := mine.drop (k := (T h.hash).length - c) (Nat.sub_le _ _)
  rw [← place] at base
  obtain ⟨y, l, eq⟩ := List.exists_cons_of_ne_nil (l := (T h.hash).drop ((T h.hash).length - c)) (by
    have := fork.le
    rw [ne_eq, List.drop_eq_nil_iff]
    omega)
  rw [eq] at base
  have shown := base.1.shown
  have own := base.1.own
  clear pos fork place bytes
  go_run
  go_keep pool blocks.texts y.hash.bytes h.prevBlockHash.bytes with q₂ heap same
  · rw [y.hash.2]
  · rw [y.hash.2]
    decide
  · exact base.1.hash
  · exact head.previous
  · rw [y.hash.2, h.prevBlockHash.2]
  replace next := next.next (q' := q₂) lib now pool bytes (by region) (by region) (by region)
    (by simp only [readMemory]) (by region) (by assumption) (by assumption) (by
      constructor <;> simp only [readMemory])
  have one : readLE heap (u 2 + 18446744073709551536#64) 8 = q₁ 10 := by simp only [readMemory]
  have two : readLE heap (u 2 + 18446744073709551528#64) 8 = q₁ 10 + 16#64 := by
    simp only [readMemory]
  have mine := next.store.tree.chain h.hash
  obtain ⟨x, l', eq'⟩ := List.exists_cons_of_ne_nil known
  rw [eq'] at mine
  have node := next.slots.node
  go_run
  by_cases extend : y.hash.bytes = h.prevBlockHash.bytes
  · rw [ite_eq_left extend, ite_eq_right (by decide)]
    refine leads_sideLine lib parts (next.scratch (q' := Btcd.RiscV.put q₂ 5 (1#64 &&& 255#64)) lib
      (fun _ _ => rfl) rfl rfl) clean stays (c := 6 * G.fee) (by omega) fun run => ?_
    refine leads_logFork rt jumps parts types four logger (run.line (by omega)) run.rest.frame
      run.top run.thread mine base ?_ ?_ ?_
    all_goals
      simp only [BitVec.add_assoc, addLiterals]
      with_reducible assumption
  · rw [ite_eq_right extend, ite_eq_left (by decide)]
    refine leads_sideLine lib parts (next.scratch (q' := Btcd.RiscV.put q₂ 5 (0#64 &&& 255#64)) lib
      (fun _ _ => rfl) rfl rfl) clean stays (c := 6 * G.fee) (by omega) fun run => ?_
    refine leads_logExtend rt jumps parts types four logger (run.line (by omega)) run.rest.frame
      run.top run.thread mine base ?_ ?_ ?_
    all_goals
      simp only [BitVec.add_assoc, addLiterals]
      with_reducible assumption

end BtcLean.Impl.ISA.RV64.Chain
