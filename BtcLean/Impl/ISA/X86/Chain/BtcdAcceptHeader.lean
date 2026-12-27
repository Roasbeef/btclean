import BtcLean.Impl.ISA.RV64.Chain.HeadersKeep
import BtcLean.Impl.ISA.X86.Chain.AcceptCode
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptFirst
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptGrow
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptRest
import BtcLean.Impl.ISA.X86.Chain.Go.Resume
import BtcLean.Impl.ISA.X86.Chain.HeaderGiven
import BtcLean.Impl.ISA.X86.Chain.HeaderOutcome

/-!
  # The function maybeAcceptBlockHeader in btcd on x86-64

  The function decides about one block header. It adds a good header to the block
  index, and it moves the end of the header chain to the new block if the chain
  of this block has more work.

  Checked claims:
  * `leads_acceptHeader`: the function returns one of the results of
    `NodeOutcome`. The index and the header chain in memory are those of this
    result.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (HeaderPass HeaderStore HeadersAt grown_length grown_some
  statusWith treeWith)
open BtcLean.Impl.ISA.RV64.Go
  (Able Extends Fresh Given IndexView World covered_front extends_keep extends_more flagWord
  hashKey statusOf)
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {P : HeaderChainParams} {u : Nat → Word}
  {m : Memory} {i v w₁ w₂ fs : Word} {s : HeaderStore} {T : Hash256 → List BlockHeader}
  {H : Hash256} {h : BlockHeader} {times : Nat → Prop} {good : Nat → Hash256 → Bool}
  {last : Option Nat → Prop} {fast check skip : Bool} {cost n : Nat} {f : Flags}

/-- The state behind the function. The nodes in the ranges `N` are new. The
storage `s'` is new or a part of the old storage. The index has the chains `T'`
with the status `status'`. The blocks that the database does not have yet are
`pending'`. The header chain ends with the block `H'`. -/
def HeadersAfter (G : Program) (V : IndexView) (P : HeaderChainParams) (S : Given) (m : Memory)
    (i v : Word) (s : HeaderStore)
    (result : (Hash256 → List BlockHeader) → (Hash256 → Word) → (Hash256 → Prop) → Hash256 → Prop)
    (heap : Memory) : Prop :=
  ∃ N s' T' status' pending' H', result T' status' pending' H' ∧
    HeadersAt G.base V P (S.keep heap N) heap i v s' T' H' ∧
    (∀ K, T' K ≠ [] → statusOf (S.keep heap N) s'.node K = status' K) ∧
    (∀ K, s'.waits K → pending' K) ∧ s'.count ≤ s.count + 1 ∧
    (∀ r ∈ N, Fresh G.base m heap [] r) ∧
    ∀ r ∈ s'.ranges, Fresh G.base m heap s.ranges r ∧ Able G.base (S.keep heap N) r

set_option maxRecDepth 65536 in
/-- The part of the run that starts with the known or new node. -/
private theorem settle {rs : List (Word × Nat)} {cost' e : Nat} {t : State}
    (rt : Runtime G) (big : BigLibrary G) (blocks : BlockLibrary G) (copy : SliceCopy G)
    (lib : IndexLibrary G V) (code : AcceptCode G t.mem)
    (given : HeaderGiven G V P S (u 0) i v w₁ w₂ times good last)
    (head : HeaderAt G S (u 3) h) (world : World G.base S m) (high : (u 4).toNat ≤ G.top)
    (able : ∀ r ∈ s.ranges, Able G.base S r) (first : HeadersAt G.base V P S m i v s T H)
    (pass : HeaderPass P fast check skip times good last T (statusOf S s.node) h)
    (few : ∀ K, (T K).length ≤ n) (small : n + 1009 < 2 ^ 29)
    (cheap : 10 * G.fee + 16 * (n + 1009) ≤ e)
    (grown : AcceptGrown G V P S rs cost' m s.ranges u f fs i v (s.node (hashKey h.prevBlockHash)) s
      (treeWith T h) (statusWith T (statusOf S s.node) h) H h e t) :
    Leads G.p G.lib t (Returned G ⟨btcdAMD64AcceptHeaderBase, u, f, m, fs⟩ rs cost' fun q heap =>
      HeadersAfter G V P S m i v s (NodeOutcome G P m fast check skip times good last T
        (statusOf S s.node) s.waits H h q heap) heap) := by
  obtain ⟨pc, base, N, s', news, far, fresh, more, live, status, less, same, count, run,
    finish⟩ := grown
  obtain ⟨_, q, g₁, heap, _⟩ := t
  dsimp only at pc base news far fresh more live status run finish code ⊢
  have base := base.symm
  subst pc base
  have given' := given.more more world.guard_in
  obtain ⟨t, o, g, j, debug, logger⟩ := given'.logger
  obtain ⟨d, db⟩ := given'.database
  have short := grown_length (h := h) few h.hash
  have low : (treeWith T h h.hash).length + 1008 < 2 ^ 29 :=
    (Nat.add_le_add_right short 1008).trans_lt small
  have cheap' : 10 * G.fee + 2 * (8 * ((treeWith T h h.hash).length + 1008)) ≤ e := by
    rw [← Nat.mul_assoc 2 8]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 16 (Nat.add_le_add_right short 1008))
      _).trans cheap
  have known := grown_some (T := T) (h := h)
  have head' := header_more more head
  have path := leads_acceptRest (f := f) (fs := fs) (g := g₁) rt big blocks copy lib db code.lock
    code.index code.view code.accept given'.types given'.logs given'.four given'.pointer
    given'.closure debug logger given'.places head' run known low cheap'
  refine path.mono fun t back => finish _ t { back with out := ?_ }
  have still : Still (S.keep heap N).I heap t.mem := back.still run.now.world high
    (List.forall_mem_append.mpr ⟨run.now.able, run.pool.able⟩)
  obtain ⟨s'', H', fresh', store, node, count', result⟩ := back.out
  have after : Extends (S.keep heap N) (S.keep t.mem N) :=
    extends_more (fun x own => more.same x own)
      (fun x own => (still x (.inl own)).trans (more.same x own)) (fun r mem => ⟨r, mem, .refl⟩)
      fun r mem x hit => still x (.inr ⟨r, mem, hit⟩)
  have state (K : Hash256) (some : treeWith T h K ≠ []) :
      statusOf (S.keep t.mem N) s''.node K = statusWith T (statusOf S s.node) h K := by
    rw [node, after.status (node ▸ store.tree) some]
    exact status K some
  have full (x : Word) (mem : x ∈ s'.dirty) (bit : readLE heap (x + 112#64) 1 &&& 1#64 ≠ 0#64) :
      ∃ K, T K ≠ [] ∧ s.waits K ∧ statusOf S s.node K &&& 1#64 ≠ 0#64 := by
    rcases less x mem with old | ⟨rfl, new⟩
    · obtain ⟨K, some, rfl⟩ := first.dirty x old
      exact ⟨K, some, old, by rwa [← more.status first.tree some]⟩
    · refine absurd ?_ bit
      change statusOf (S.keep heap N) s'.node h.hash &&& 1#64 = 0#64
      rw [status _ grown_some, new]
      rfl
  have wait (none : s''.dirty = ∅) (K : Hash256) (mem : s''.waits K) : False := by
    rw [HeaderStore.waits, none] at mem
    exact Finset.notMem_empty _ mem
  have place : HeadersAt G.base V P (S.keep t.mem N) t.mem i v s'' (treeWith T h) H' :=
    store.more after
  have rest : s''.count ≤ s.count + 1 ∧ (∀ r ∈ N, Fresh G.base m t.mem [] r) ∧
      ∀ r ∈ s''.ranges, Fresh G.base m t.mem s.ranges r ∧ Able G.base (S.keep t.mem N) r := by
    refine ⟨count'.trans_le count, fun r mem x hit => ?_, fun r mem => ?_⟩
    · obtain ⟨a, b, c, d⟩ := news r mem x hit
      exact ⟨a, b, back.live x c, d⟩
    · have new := (fresh' r mem).chain fresh live
      exact ⟨new, (new.able world able).keep ((fresh' r mem).apart
        (fun t one x hit => (news t one x hit).2.2.1) far)⟩
  rcases result with ⟨zero, some, rfl, both, x, mem, bit⟩ | ⟨one, two, none, both⟩
  · refine ⟨N, s'', _, _, _, _, .failed pass (full x mem bit) ⟨zero, some⟩, place, state,
      fun K mem => ?_, rest⟩
    by_cases eq : K = h.hash
    · exact .inl eq
    · rw [HeaderStore.waits, node, same K eq, both] at mem
      refine .inr ((less _ mem).resolve_right fun new => eq ?_)
      exact run.store.tree.injective run.store.heads grown_some ((same K eq).trans new.1)
  · rcases both with ⟨follows, yes, rfl⟩ | ⟨stays, no, rfl⟩
    · exact ⟨N, s'', _, _, _, _, .best pass follows ⟨yes, one, two⟩, place, state, wait none, rest⟩
    · exact ⟨N, s'', _, _, _, _, .side pass stays ⟨no, one, two⟩, place, state, wait none, rest⟩

/-- The function may write the storage of the index and of the view. -/
private theorem reuse {depth : Nat} {heap : Memory}
    (ready : Ready G S u m (acceptRanges u i v s.array s.room) (s.map ++ s.marks) depth cost)
    (able : ∀ r ∈ s.map ++ s.marks, Able G.base S r)
    (live : ∀ x, G.heap.live m x → G.heap.live heap x) :
    ∀ r ∈ s.ranges, Able G.base S r ∧ Fresh G.base m heap s.ranges r := by
  have able' : ∀ r ∈ s.ranges, Able G.base S r :=
    List.forall_mem_cons.mpr ⟨ready.able _ (by simp), able⟩
  have used : ∀ r ∈ s.ranges, ∀ x, Hits r x → G.heap.live m x :=
    List.forall_mem_cons.mpr ⟨fun x hit => (ready.held (s.array, 8 * s.room) (by simp) x hit).live,
      fun r mem x hit => (ready.shown r mem x hit).live⟩
  exact fun r mem => ⟨able' r mem, fun x hit => ⟨(able' r mem x hit).1, (able' r mem x hit).2.1,
    live x (used r mem x hit), fun _ => ⟨r, mem, hit⟩⟩⟩

/-- The state behind the first part, with the ranges of the whole run. -/
private theorem resume {S' : Given} {a : Word} {e : Nat} {q : Nat → Word} {heap : Memory}
    (lib : IndexLibrary G V)
    (ready : Ready G S u m (acceptRanges u i v s.array s.room) (s.map ++ s.marks)
      (G.deep + 816 + 256) cost)
    (able : ∀ r ∈ s.map ++ s.marks, Able G.base S r)
    (away : ∀ r ∈ s.map ++ s.marks, Away r [(u 4, 8)])
    (spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (store : HeadersAt G.base V P S m i v s T H)
    (eq : S' = S.keep m (s.kept i v))
    (st : AcceptState G S' u m i v (s.node (hashKey h.prevBlockHash)) a cost e q heap) :
    AcceptRun G V P S (acceptRanges u i v s.array s.room ++ (s.map ++ s.marks)) cost m
      s.ranges u i v (s.node (hashKey h.prevBlockHash)) a s T H e q heap := by
  subst eq
  have now := now_resume (hs := s.map ++ s.marks) st.now ready (extends_keep ready.world.still)
    (by region)
  have at_ : u 4 + 18446744073709551360#64 = u 4 - BitVec.ofNat 64 256 := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  have pool := ((ready.pool (l := []) (n := 256) able away (by omega) at_).later st.now.live).less
    (qs := (u 4 + 18446744073709551360#64, 256) :: (u 4, 8) :: acceptRanges u i v s.array s.room)
    fun r mem => ⟨r, by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .tail _ (List.mem_append_right _ (.head _))
        · exact .tail _ (List.mem_append_left _ mem), .refl⟩
  exact {
    ready := ready.known (l := [])
    mid := st.mid
    now := now
    pool := pool
    fresh := fun r mem => (reuse ready able st.now.live r mem).2
    spill := spill
    slots := st.slots
    store := headers_stay store lib st.now.world.still st.free st.free' }

set_option maxRecDepth 65536 in
/-- The function decides about one block header. -/
theorem leads_acceptHeader (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (sort : SortLibrary G) (hashes : HashLibrary G) (blocks : BlockLibrary G) (copy : SliceCopy G)
    (lib : IndexLibrary G V) (code : AcceptCode G m)
    (ready : Ready G S u m (acceptRanges u i v s.array s.room) (s.map ++ s.marks)
      (G.deep + 816 + 256) cost)
    (able : ∀ r ∈ s.map ++ s.marks, Able G.base S r)
    (away : ∀ r ∈ s.map ++ s.marks, Away r [(u 4, 8)])
    (spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (given : HeaderGiven G V P S (u 0) i v w₁ w₂ times good last)
    (head : HeaderAt G S (u 3) h) (store : HeadersAt G.base V P S m i v s T H)
    (word : readLE m (u 0 + 240#64) 8 = w₁) (word' : readLE m (u 0 + 248#64) 8 = w₂)
    (positive : 0 < P.pow.powLimit) (bounds : P.pow.RetargetArithmeticBounded)
    (slow : P.pow.noRetargeting = true → fast = false)
    (flags : u 1 &&& 1#64 = flagWord fast)
    (flag' : BitVec.setWidth 8 (u 7) = if skip then 1#8 else 0#8)
    (few : ∀ K, (T K).length ≤ n) (small : n + 1009 < 2 ^ 29)
    (cheap : 84 * G.fee + 1264 + (V.total s.count + V.total s.dirty.card) + 16 * (n + 1009) ≤
      cost) :
    Leads G.p G.lib ⟨btcdAMD64AcceptHeaderBase, u, f, m, fs⟩
      (Returned G ⟨btcdAMD64AcceptHeaderBase, u, f, m, fs⟩
        (acceptRanges u i v s.array s.room ++ (s.map ++ s.marks)) cost fun q heap =>
          HeadersAfter G V P S m i v s (NodeOutcome G P m fast (u 1 &&& 2#64 == 0#64) skip times
            good last T (statusOf S s.node) s.waits H h q heap) heap) := by
  obtain ⟨e, sum⟩ : ∃ e, e + (74 * G.fee + 1264 + (V.total s.count + V.total s.dirty.card)) =
      cost := ⟨_, Nat.sub_add_cancel (by
    generalize 16 * (n + 1009) = k at cheap
    omega)⟩
  have rest : 10 * G.fee + 16 * (n + 1009) ≤ e := by
    generalize 16 * (n + 1009) = k at cheap ⊢
    generalize 1264 = k at cheap sum
    omega
  clear cheap
  have still := ready.world.still
  have guard := ready.world.guard_in
  have places := given.places
  have more : Extends S (S.keep m (s.kept i v)) := extends_keep still
  have given' := given.more more guard
  obtain ⟨t, o, g, j, debug, logger⟩ := given'.logger
  obtain ⟨c, clock⟩ := given'.clock
  have same (K : Hash256) (some : T K ≠ []) :
      statusOf (S.keep m (s.kept i v)) s.node K = statusOf S s.node K := more.status store.tree some
  have path := leads_acceptFirst (g₀ := f) (fs := fs) rt big math sort hashes lib code.work
    code.header code.context code.points code.time code.accept code.index code.view given'.types
    given'.logs given'.tables given'.globals debug
    (headers_ready store ready places.off places.off') spill
    given'.places (store.index still places.object.toShown) (more.tree store.tree) store.heads
    (store.viewAt still places.object'.toShown)
    (by simpa only [BitVec.add_assoc, addLiterals] using store.lock.2.1) store.free
    (header_more more head) given'.net given'.versions clock given'.checks word word' positive
    bounds flags flag' (by generalize 1264 = k at sum ⊢; omega)
  refine (path.frozen G.keep).bind fun t ⟨phase, frozen⟩ => ?_
  rcases phase with back | ⟨at_, base, a, st, rfl, other, pass⟩
  · obtain ⟨still', free, free', result⟩ := back.out
    refine .done (back.wider (covered_front (by region)) le_rfl fun _ => ?_)
    have after : Extends S (S.keep t.mem []) :=
      extends_keep fun x own => (still' x (.inl own)).trans (more.same x own)
    have store' := (headers_stay store lib still' free free').more after
    refine ⟨[], s, T, statusOf S s.node, s.waits, H, ?_, store',
      fun K some => after.status store.tree some, fun _ => id, Nat.le_succ _,
      fun _ mem => (nomatch mem), ?_⟩
    · rcases result with ⟨c, bad, error⟩ | ⟨some, clean, on, yes⟩
      · exact .refused c (bad.congr same) error
      · exact .known some (same _ some ▸ clean) on yes
    · exact fun r mem => ⟨(reuse ready able back.live r mem).2,
        (reuse ready able back.live r mem).1.keep fun _ mem => (nomatch mem)⟩
  · obtain ⟨_, q, g₁, heap, _⟩ := t
    dsimp only at at_ base st frozen ⊢
    have base := base.symm
    subst at_ base
    have run := resume lib ready able away spill store rfl st
    replace pass := pass.congr same
    replace code := code.frozen frozen
    refine (Leads.frozen G.keep (post := AcceptGrown G V P S
      (acceptRanges u i v s.array s.room ++ (s.map ++ s.marks)) cost m s.ranges u f fs i v
      (s.node (hashKey h.prevBlockHash)) s (treeWith T h) (statusWith T (statusOf S s.node) h) H h
      e) ?_).bind fun t ⟨grown, frozen⟩ => ?_
    · by_cases new : T h.hash = []
      · have zero : s.node (hashKey h.hash) = 0#64 := (store.tree.chain h.hash).nil_iff.mpr new
        have heads := store.heads.grown pass bounds.2.2.1 slow
        unfold treeWith at heads ⊢
        unfold statusWith
        rw [ite_eq_left new] at heads ⊢
        rw [ite_eq_left new]
        rw [zero] at run
        have grow := leads_acceptGrow (f := f) (fs := fs) (g := g₁) rt big math hashes lib code.lock
          code.work code.header code.index code.accept given.types given.globals places head run
          pass.known new heads ((Nat.add_le_add_right (few _) 1).trans_lt (by omega))
          (by generalize 1264 = k at sum ⊢; omega)
        refine grow.mono fun t back => ?_
        convert back using 1
        generalize 1264 = k at sum ⊢
        omega
      · unfold treeWith statusWith
        rw [ite_eq_right new, ite_eq_right new]
        exact leads_acceptOld (k := e) lib code.accept run new
          (by generalize 1264 = k at sum ⊢; omega)
    · exact settle rt big blocks copy lib (code.frozen frozen) given head ready.world
        (by have := ready.high; omega)
        (fun r mem => (reuse ready able (fun _ => id) r mem).1) store pass
        few small rest grown

end BtcLean.Impl.ISA.X86.Chain
