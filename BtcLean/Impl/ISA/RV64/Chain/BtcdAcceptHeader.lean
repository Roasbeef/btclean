import BtcLean.Impl.ISA.RV64.Chain.AcceptCode
import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptFirst
import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptGrow
import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptRest
import BtcLean.Impl.ISA.RV64.Chain.HeaderGiven
import BtcLean.Impl.ISA.RV64.Chain.HeaderOutcome
import BtcLean.Impl.ISA.RV64.Chain.HeadersKeep

/-!
  # The function maybeAcceptBlockHeader in btcd on RV64

  The function decides about one block header. It adds a good header to the block
  index, and it moves the end of the header chain to the new block if the chain
  of this block has more work. btcd does not check a header again if the index
  has it, and it does not save the index for it.

  Checked claims:
  * `leads_acceptHeader`: the function returns one of the results of
    `NodeOutcome`. The index and the header chain in memory are those of this
    result.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {P : HeaderChainParams} {u : Nat → Word}
  {m : Memory} {i v w₁ w₂ : Word} {s : HeaderStore} {T : Hash256 → List BlockHeader}
  {H : Hash256} {h : BlockHeader} {times : Nat → Prop} {good : Nat → Hash256 → Bool}
  {last : Option Nat → Prop} {fast check skip : Bool} {cost n : Nat}

/-- The state behind the function. The nodes in the ranges `N` are new. The
storage `s'` is new or a part of the old storage. The index has the chains `T'`
with the status `status'`. The blocks that the database does not have yet are
`pending'`. The header chain ends with the block `H'`. -/
def HeadersAfter (G : Program) (V : IndexView) (P : HeaderChainParams) (S : Given) (m : Memory)
    (i v : Word) (s : HeaderStore)
    (result : (Hash256 → List BlockHeader) → (Hash256 → Word) → (Hash256 → Prop) → Hash256 → Prop)
    (heap : Memory) : Prop :=
  ∃ N s' T' status' pending' H', result T' status' pending' H' ∧
    HeadersAt G V P (S.keep heap N) heap i v s' T' H' ∧
    (∀ K, T' K ≠ [] → statusOf (S.keep heap N) s'.node K = status' K) ∧
    (∀ K, s'.waits K → pending' K) ∧ s'.count ≤ s.count + 1 ∧ (∀ r ∈ N, Fresh G m heap [] r) ∧
    ∀ r ∈ s'.ranges, Fresh G m heap s.ranges r ∧ Able G (S.keep heap N) r

set_option maxRecDepth 65536 in
/-- The part of the run that starts with the known or new node. -/
private theorem settle {rs : List (Word × Nat)} {cost' e : Nat} {t : State}
    (rt : Runtime G) (big : BigLibrary G) (blocks : BlockLibrary G) (copy : SliceCopy G)
    (lib : IndexLibrary G V) (code : AcceptCode G t.mem)
    (given : HeaderGiven G V P S (u 10) i v w₁ w₂ times good last)
    (head : HeaderAt G S (u 11) h) (world : World G S m) (high : (u 2).toNat ≤ G.top)
    (able : ∀ r ∈ s.ranges, Able G S r) (first : HeadersAt G V P S m i v s T H)
    (pass : HeaderPass P fast check skip times good last T (statusOf S s.node) h)
    (few : ∀ K, (T K).length ≤ n) (small : n + 1009 < 2 ^ 29)
    (cheap : 10 * G.fee + 16 * (n + 1009) ≤ e)
    (grown : AcceptGrown G V P S m rs cost' s.ranges u i v (s.node (hashKey h.prevBlockHash)) s
      (treeWith T h) (statusWith T (statusOf S s.node) h) H h e t) :
    Leads G.p G.lib t (Returned G ⟨btcdRV64AcceptHeaderBase, u, m⟩ rs cost' fun q heap =>
      HeadersAfter G V P S m i v s (NodeOutcome G P m fast check skip times good last T
        (statusOf S s.node) s.waits H h q heap) heap) := by
  obtain ⟨pc, N, s', news, far, fresh, more, live, status, less, same, count, run,
    finish⟩ := grown
  obtain ⟨_, q, heap⟩ := t
  dsimp only at pc news far fresh more live status run finish code ⊢
  subst pc
  have given' := given.more more world.guard_in
  obtain ⟨t, o, g, f, debug, logger⟩ := given'.logger
  obtain ⟨d, db⟩ := given'.database
  have short := grown_length (h := h) few h.hash
  have low : (treeWith T h h.hash).length + 1008 < 2 ^ 29 :=
    (Nat.add_le_add_right short 1008).trans_lt small
  have cheap' : 10 * G.fee + 2 * (8 * ((treeWith T h h.hash).length + 1008)) ≤ e := by
    rw [← Nat.mul_assoc 2 8]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 16 (Nat.add_le_add_right short 1008))
      _).trans cheap
  have known := grown_some (T := T) (h := h)
  have head' := more.header head
  have parts := accept_parts code.accept
  have path := leads_acceptRest rt big blocks copy lib db code.jumps code.lock code.index code.view
    parts given'.types given'.logs given'.four given'.pointer given'.closure
    debug logger given'.places head' run known low cheap'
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
  have place : HeadersAt G V P (S.keep t.mem N) t.mem i v s'' (treeWith T h) H' := store.more after
  have rest : s''.count ≤ s.count + 1 ∧ (∀ r ∈ N, Fresh G m t.mem [] r) ∧
      ∀ r ∈ s''.ranges, Fresh G m t.mem s.ranges r ∧ Able G (S.keep t.mem N) r := by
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

set_option maxRecDepth 65536 in
/-- The part of the run for a node that is not on the header chain. -/
private theorem known {cost' e : Nat} {q : Nat → Word} {heap : Memory}
    (rt : Runtime G) (big : BigLibrary G) (blocks : BlockLibrary G) (copy : SliceCopy G)
    (lib : IndexLibrary G V) (code : AcceptCode G heap)
    (given : HeaderGiven G V P S (u 10) i v w₁ w₂ times good last)
    (head : HeaderAt G S (u 11) h) (world : World G S m) (high : (u 2).toNat ≤ G.top)
    (able : ∀ r ∈ s.ranges, Able G S r) (first : HeadersAt G V P S m i v s T H)
    (some : T h.hash ≠ []) (clean : statusOf S s.node h.hash &&& 12#64 = 0#64)
    (off : ¬T h.hash <:+ T H) (few : (T h.hash).length ≤ n) (small : n + 1009 < 2 ^ 29)
    (cheap : 10 * G.fee + 16 * (n + 1009) ≤ e)
    (run : AcceptRun G V P S ⟨u 2, acceptRanges u i v s.array s.room ++ (s.map ++ s.marks),
      cost', m⟩ s.ranges u i v (s.node (hashKey h.prevBlockHash)) (s.node (hashKey h.hash)) s T H
      e q heap) :
    Leads G.p G.lib ⟨0x2dc4de#64, q, heap⟩ (Returned G ⟨btcdRV64AcceptHeaderBase, u, m⟩
      (acceptRanges u i v s.array s.room ++ (s.map ++ s.marks)) cost' fun q heap =>
        HeadersAfter G V P S m i v s (NodeOutcome G P m fast check skip times good last T
          (statusOf S s.node) s.waits H h q heap) heap) := by
  obtain ⟨t, o, g, f, debug, logger⟩ := given.logger
  have parts := accept_parts code.accept
  have low : (T h.hash).length + 1008 < 2 ^ 29 :=
    (Nat.add_le_add_right (Nat.le_succ_of_le few) 1008).trans_lt small
  have cheap' : 7 * G.fee + 2 * (8 * ((T h.hash).length + 1008)) ≤ e := by
    have long : 16 * (T h.hash).length ≤ 16 * n := Nat.mul_le_mul_left _ few
    omega
  have path := leads_acceptChoice rt big blocks copy lib code.jumps code.view parts given.types
    given.logs given.four given.pointer debug logger given.places head (D := ∅) run rfl some
    low cheap'
  refine path.mono fun t back => { back with out := ?_ }
  have still : Still S.I m t.mem := back.still world high
    (List.forall_mem_append.mpr ⟨fun r mem => run.now.able r (List.mem_cons_of_mem _ mem),
      run.pool.able⟩)
  obtain ⟨s'', H', fresh', store, node, count', result⟩ := back.out
  have after : Extends S (S.keep t.mem []) :=
    extends_keep fun x own => (still x own).trans (world.still x own)
  have state (K : Hash256) (some : T K ≠ []) :
      statusOf (S.keep t.mem []) s''.node K = statusOf S s.node K := by
    rw [node]
    exact after.status first.tree some
  have place : HeadersAt G V P (S.keep t.mem []) t.mem i v s'' T H' := store.more after
  have rest : s''.count ≤ s.count + 1 ∧ (∀ r ∈ ([] : List (Word × Nat)), Fresh G m t.mem [] r) ∧
      ∀ r ∈ s''.ranges, Fresh G m t.mem s.ranges r ∧ Able G (S.keep t.mem []) r := by
    refine ⟨count'.trans_le (Nat.le_succ _), fun _ mem => (nomatch mem), fun r mem => ?_⟩
    have new := fresh' r mem
    exact ⟨new, (new.able world able).keep fun _ mem => (nomatch mem)⟩
  have waits (K : Hash256) (same : s''.dirty = s.dirty) (mem : s''.waits K) : s.waits K := by
    rwa [HeaderStore.waits, node, same] at mem
  rcases result with ⟨-, -, -, -, x, mem, -⟩ | ⟨one, two, dirty, both⟩
  · exact absurd mem (Finset.notMem_empty x)
  rcases both with ⟨follows, yes, rfl⟩ | ⟨stays, no, rfl⟩
  · exact ⟨[], s'', _, _, _, _, .storedBest some clean off follows ⟨yes, one, two⟩, place, state,
      fun K => waits K dirty, rest⟩
  · exact ⟨[], s'', _, _, _, _, .storedSide some clean off stays ⟨no, one, two⟩, place, state,
      fun K => waits K dirty, rest⟩

/-- The function may write the storage of the index and of the view. -/
private theorem reuse {depth : Nat} {heap : Memory}
    (ready : Ready G S u m (acceptRanges u i v s.array s.room) (s.map ++ s.marks) depth cost)
    (able : ∀ r ∈ s.map ++ s.marks, Able G S r)
    (live : ∀ x, G.heap.live m x → G.heap.live heap x) :
    ∀ r ∈ s.ranges, Able G S r ∧ Fresh G m heap s.ranges r := by
  have able' : ∀ r ∈ s.ranges, Able G S r :=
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
      (G.deep + 808 + 248) cost)
    (able : ∀ r ∈ s.map ++ s.marks, Able G S r) (store : HeadersAt G V P S m i v s T H)
    (frame : AcceptFrame G u i v)
    (eq : S' = S.keep m (s.kept i v))
    (st : AcceptState G S' u m i v (s.node (hashKey h.prevBlockHash)) a cost e q heap) :
    AcceptRun G V P S ⟨u 2, acceptRanges u i v s.array s.room ++ (s.map ++ s.marks), cost, m⟩
      s.ranges u i v (s.node (hashKey h.prevBlockHash)) a s T H e q heap := by
  subst eq
  have now := st.now.resume (hs := s.map ++ s.marks) ready (extends_keep ready.world.still)
    (by region)
  have at_ : u 2 + 18446744073709551368#64 = u 2 - BitVec.ofNat 64 248 := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  have pool := (ready.pool (l := []) (n := 248) able (fun _ _ _ mem => (nomatch mem)) (by omega)
    at_).later st.now.live
  have frame' := ready.frame (n := 248) (by omega)
  rw [← at_] at frame'
  have apart := (ready.known (l := [])).separate
  simp only [Separate, List.append_nil, and_true] at apart
  obtain ⟨b₀, b₁, b₂, b₃, b₄, -⟩ := apart
  exact {
    now := now
    pool := pool
    fresh := fun r mem => (reuse ready able st.now.live r mem).2
    rest := ⟨frame.link, frame.thread, frame.frame, frame.spill,
      fun r mem => frame' r (List.mem_append_left _ mem), b₀, b₁, b₂, b₃, b₄⟩
    top := st.top
    thread := st.thread
    slots := st.slots
    store := store.stay lib st.now.world.still st.free st.free' }

/-- The function decides about one block header. -/
theorem leads_acceptHeader (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (sort : SortLibrary G) (hashes : HashLibrary G) (blocks : BlockLibrary G) (copy : SliceCopy G)
    (lib : IndexLibrary G V) (code : AcceptCode G m)
    (ready : Ready G S u m (acceptRanges u i v s.array s.room) (s.map ++ s.marks)
      (G.deep + 808 + 248) cost)
    (able : ∀ r ∈ s.map ++ s.marks, Able G S r)
    (spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (given : HeaderGiven G V P S (u 10) i v w₁ w₂ times good last)
    (head : HeaderAt G S (u 11) h) (store : HeadersAt G V P S m i v s T H)
    (word : readLE m (u 10 + 240#64) 8 = w₁) (word' : readLE m (u 10 + 248#64) 8 = w₂)
    (positive : 0 < P.pow.powLimit) (bounds : P.pow.RetargetArithmeticBounded)
    (slow : P.pow.noRetargeting = true → fast = false)
    (flags : u 12 &&& 1#64 = flagWord fast) (flag' : u 13 &&& 0xff#64 = flagWord skip)
    (few : ∀ K, (T K).length ≤ n) (small : n + 1009 < 2 ^ 29)
    (cheap : 84 * G.fee + 1264 + (V.total s.count + V.total s.dirty.card) + 16 * (n + 1009) ≤
      cost) :
    Leads G.p G.lib ⟨btcdRV64AcceptHeaderBase, u, m⟩
      (Returned G ⟨btcdRV64AcceptHeaderBase, u, m⟩
        (acceptRanges u i v s.array s.room ++ (s.map ++ s.marks)) cost fun q heap =>
          HeadersAfter G V P S m i v s (NodeOutcome G P m fast (u 12 &&& 2#64 == 0#64) skip times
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
  obtain ⟨t, o, g, f, debug, logger⟩ := given'.logger
  obtain ⟨c, clock⟩ := given'.clock
  have same (K : Hash256) (some : T K ≠ []) :
      statusOf (S.keep m (s.kept i v)) s.node K = statusOf S s.node K := more.status store.tree some
  have path := leads_acceptFirst rt big math sort hashes lib code.jumps code.work code.header
    code.context code.points code.time code.accept code.index code.view given'.types given'.logs
    given'.tables given'.globals debug (store.ready ready places.off places.off') spill
    given'.places (store.index still places.object.toShown) (more.tree store.tree) store.heads
    (store.viewAt still places.object'.toShown)
    (by simpa only [BitVec.add_assoc, addLiterals] using store.lock.2.1) store.free
    (more.header head) given'.net given'.versions clock given'.checks word word' positive bounds
    flags flag' (by generalize 1264 = k at sum ⊢; omega)
  refine (path.frozen G.keep).bind fun t ⟨phase, frozen⟩ => ?_
  rcases phase with (back | ⟨at_, a, st, frame, new, pass⟩) | ⟨frame, at_, st, some, clean, off⟩
  · obtain ⟨still', free, free', result⟩ := back.out
    refine .done (back.wider (covered_front (by region)) le_rfl fun _ => ?_)
    have after : Extends S (S.keep t.mem []) :=
      extends_keep fun x own => (still' x (.inl own)).trans (more.same x own)
    have store' := (store.stay lib still' free free').more after
    refine ⟨[], s, T, statusOf S s.node, s.waits, H, ?_, store',
      fun K some => after.status store.tree some, fun _ => id, Nat.le_succ _,
      fun _ mem => (nomatch mem), ?_⟩
    · rcases result with ⟨c, bad, error⟩ | ⟨some, clean, on, yes⟩
      · exact .refused c (bad.congr same) error
      · exact .known some (same _ some ▸ clean) on yes
    · exact fun r mem => ⟨(reuse ready able back.live r mem).2,
        (reuse ready able back.live r mem).1.keep fun _ mem => (nomatch mem)⟩
  · obtain ⟨_, q, heap⟩ := t
    dsimp only at at_ st frozen ⊢
    subst at_
    have run := resume lib ready able store frame rfl st
    replace pass := pass.congr same
    replace code := code.frozen frozen
    have parts := accept_parts code.accept
    refine (Leads.frozen G.keep (post := AcceptGrown G V P S m
      (acceptRanges u i v s.array s.room ++ (s.map ++ s.marks)) cost s.ranges u i v
      (s.node (hashKey h.prevBlockHash)) s (treeWith T h) (statusWith T (statusOf S s.node) h) H h
      e) ?_).bind fun t ⟨grown, frozen⟩ => ?_
    · have heads := store.heads.grown pass bounds.2.2.1 slow
      unfold treeWith at heads ⊢
      unfold statusWith
      rw [ite_eq_left new] at heads ⊢
      rw [ite_eq_left new]
      have grow := leads_acceptGrow rt big math hashes lib code.jumps code.lock code.work
        code.header code.index parts given.types given.globals places head run pass.known new
        heads ((Nat.add_le_add_right (few _) 1).trans_lt (by omega))
        (by generalize 1264 = k at sum ⊢; omega)
      refine grow.mono fun t back => ?_
      convert back using 1
      generalize 1264 = k at sum ⊢
      omega
    · exact settle rt big blocks copy lib (code.frozen frozen) given head ready.world
        ready.stack.high
        (fun r mem => (reuse ready able (fun _ => id) r mem).1) store pass
        few small rest grown
  · obtain ⟨_, q, heap⟩ := t
    dsimp only at at_ st frozen ⊢
    subst at_
    have run := resume lib ready able store frame rfl st
    replace code := code.frozen frozen
    exact known rt big blocks copy lib code given head ready.world ready.stack.high
      (fun r mem => (reuse ready able (fun _ => id) r mem).1) store some (same _ some ▸ clean)
      off (few _) small (by generalize 1264 = k at sum ⊢; omega) run

end BtcLean.Impl.ISA.RV64.Chain
