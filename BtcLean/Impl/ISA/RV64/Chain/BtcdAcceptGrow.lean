import BtcLean.Impl.ISA.RV64.Chain.AcceptCalls
import BtcLean.Impl.ISA.RV64.Chain.AcceptParts
import BtcLean.Impl.ISA.RV64.Chain.AcceptRun
import BtcLean.Impl.ISA.RV64.Chain.BtcdInitNode
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderSite
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.RV64.Chain.HeadersMore

/-!
  # The new node in btcd's maybeAcceptBlockHeader

  Checked claims:
  * `leads_acceptOld`: a node that is in the index stays as it is.
  * `leads_acceptGrow`: the function makes a node for the new header and adds it
    to the index. The rest of the function is a run with this node as an input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {P : HeaderChainParams} {u q r : Nat → Word}
  {m heap m₀ : Memory} {i v p a : Word} {s : HeaderStore} {T T' : Hash256 → List BlockHeader}
  {H : Hash256} {h : BlockHeader} {rs old : List (Word × Nat)} {cost e k : Nat}
  {l : List BlockHeader}

/-- The function has reached the call of `flushToDB`. The index has a node for the
header `h`. The block `K` has the status `status K`. The objects `N` are new and
never change again. The rest is a run of its own. -/
def AcceptGrown (G : Program) (V : IndexView) (P : HeaderChainParams) (S : Given) (m₀ : Memory)
    (rs : List (Word × Nat)) (cost : Nat) (old : List (Word × Nat)) (u : Nat → Word) (i v p : Word)
    (s : HeaderStore) (T : Hash256 → List BlockHeader) (status : Hash256 → Word) (H : Hash256)
    (h : BlockHeader) (e : Nat) (t : State) : Prop :=
  t.pc = 0x2da048#64 ∧ ∃ N s', (∀ r ∈ N, Fresh G m₀ t.mem [] r) ∧
    (∀ r ∈ s'.ranges, Away r N) ∧ (∀ r ∈ s'.ranges, Fresh G m₀ t.mem old r) ∧
    Extends S (S.keep t.mem N) ∧ (∀ x, G.heap.live m₀ x → G.heap.live t.mem x) ∧
    (∀ K, T K ≠ [] → statusOf (S.keep t.mem N) s'.node K = status K) ∧
    (∀ x ∈ s'.dirty, x ∈ s.dirty ∨ x = s'.node (hashKey h.hash) ∧ status h.hash = 16#64) ∧
    (∀ K ≠ h.hash, s'.node (hashKey K) = s.node (hashKey K)) ∧ s'.count ≤ s.count + 1 ∧
    AcceptRun G V P (S.keep t.mem N) ⟨u 2, ((u 2 + 18446744073709551368#64, 248) ::
      acceptRanges u i v s'.array s'.room) ++ (s'.map ++ s'.marks), e, t.mem⟩ s'.ranges u i v p
      (s'.node (hashKey h.hash)) s' T H e t.regs t.mem ∧
    ∀ out t', Returned G ⟨btcdRV64AcceptHeaderBase, u, t.mem⟩
      (((u 2 + 18446744073709551368#64, 248) :: acceptRanges u i v s'.array s'.room) ++
        (s'.map ++ s'.marks)) e out t' →
      Returned G ⟨btcdRV64AcceptHeaderBase, u, m₀⟩ rs cost out t'

set_option maxRecDepth 65536 in
/-- The function keeps the node of a header that is in the index. -/
theorem leads_acceptOld (lib : IndexLibrary G V)
    (parts : Linked G.p AcceptPart.image m)
    (run : AcceptRun G V P S ⟨u 2, rs, cost, m₀⟩ old u i v p (s.node (hashKey h.hash)) s T H e q m)
    (known : T h.hash ≠ []) (cheap : k ≤ e) :
    Leads G.p G.lib ⟨0x2da014#64, q, m⟩
      (AcceptGrown G V P S m₀ rs cost old u i v p s T (statusOf S s.node) H h k) := by
  obtain ⟨now, pool, fresh, rest, top, thread, ⟨back, chain, header, flags, skip, previous, parent,
    node⟩, store⟩ := run
  have rest' := rest
  obtain ⟨link, thread', frame, spill, away, away₁, away₂, away₃, away₄, away₅⟩ := rest
  delta acceptRanges at now pool away
  have some : s.node (hashKey h.hash) ≠ 0#64 := (store.tree.chain h.hash).nil_iff.not.mpr known
  have still := now.world.still
  go_run
  rw [ite_eq_right some]
  go_run 52
  have after := (now.stores (m' := Btcd.RiscV.storeLE 8 m (u 2 + 18446744073709551520#64)
    (s.node (hashKey h.hash))) (by region)).cheaper cheap
  have pool' := pool.stores (m' := Btcd.RiscV.storeLE 8 m (u 2 + 18446744073709551520#64)
    (s.node (hashKey h.hash))) now.able (by region)
  have none {r : Word × Nat} : Away r [] := fun _ mem => (nomatch mem)
  obtain ⟨own, pool', self, finish⟩ := after.own_run (r := u) (N := [])
    (pc := btcdRV64AcceptHeaderBase)
    (w' := (u 2 + 18446744073709551368#64, 248) :: acceptRanges u i v s.array s.room) pool'
    (fun _ mem => (nomatch mem)) (by delta acceptRanges; region) (by delta acceptRanges; region)
    (fun _ _ => none) fun _ _ => none
  have more : Extends S (S.keep _ []) := extends_keep after.world.still
  refine .done ⟨rfl, [], s, fun _ mem => (nomatch mem), fun _ _ => none, ?_, more, after.live,
    fun _ some => more.status store.tree some, fun _ => .inl, fun _ _ => rfl, Nat.le_succ _, ?_,
    finish⟩
  · refine List.forall_mem_cons.mpr ⟨(fresh _ (.head _)).last (after.held _ ?_), fun r mem =>
      (fresh r (.tail _ mem)).last (pool'.held r mem)⟩
    simp
  · refine ⟨own, pool', ?_, rest', ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      (store.same lib ?_ ?_ ?_ ?_ ?_).more more⟩
    all_goals dsimp only
    all_goals try (first | with_reducible assumption | simp only [↓readPut, readMemory])
    · intro r mem x hit
      obtain ⟨one, two, three, _⟩ := self r (by
        rcases List.mem_cons.mp mem with rfl | mem
        · simp
        · exact List.mem_append_right _ mem) x hit
      exact ⟨one, two, three, fun _ => ⟨r, mem, hit⟩⟩
    · region
    · region
    · region
    · have := store.free
      simp only [readMemory]
    · exact List.forall_mem_cons.mpr ⟨by region, pool.same (w := [(u 2 + 18446744073709551520#64,
        8)]) (by region) (by region)⟩

/-- The new node is the last block of a chain. -/
private theorem leads_initNew (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (hashes : HashLibrary G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (work : Linked G.p BtcdWorkRV64.image m) (code : Linked G.p BtcdHeaderRV64.image m)
    (types : BtcdTypes S) (globals : BtcdGlobals G S)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (r 10, 120)] [] (G.deep + 128 + 72 + 256)
      (10 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (obj : Owned G.p.readable G.p.writable 8 (r 10, 120))
    (head : HeaderAt G S (r 11) h) (parent : ChainAt G S (r 12) l) (low : l.length + 1 < 2 ^ 31)
    (some : r 10 ≠ 0#64) :
    Leads G.p G.lib ⟨btcdRV64InitNodeBase, r, m⟩
      (Returned G ⟨btcdRV64InitNodeBase, r, m⟩ [(r 2 + 8#64, 24), (r 10, 120)] (10 * G.fee)
        fun _ heap => ∃ w d cap, Fresh G m heap [] (w, 32) ∧ Fresh G m heap [] (d, 8 * cap) ∧
          ChainAt G (S.keep heap [(r 10, 112), (w, 32), (d, 8 * cap)]) (r 10) (h :: l) ∧
          readLE heap (r 10) 8 = r 12 ∧ Symbolic.Bytes heap (r 10 + 16#64) h.hash.bytes) := by
  refine (leads_initNode rt big math hashes jumps work code types globals ready spill obj head
    parent low).mono fun t back => { back with out := ?_ }
  obtain ⟨w, d, cap, one, two, chain⟩ :=
    back.out.chain (ready.still back) parent some obj.toShown low
  obtain ⟨_, _, _, _, _, words, _⟩ := id back.out
  exact ⟨w, d, cap, one, two, chain, words.parent, words.hash⟩

set_option maxRecDepth 65536 in
/-- The function makes a node for a header that is not in the index. -/
theorem leads_acceptGrow (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (hashes : HashLibrary G) (lib : IndexLibrary G V)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (work : Linked G.p BtcdWorkRV64.image m) (code : Linked G.p BtcdHeaderRV64.image m)
    (indexes : Linked G.p BtcdIndexRV64.image m) (parts : Linked G.p AcceptPart.image m)
    (types : BtcdTypes S) (globals : BtcdGlobals G S) (places : HeaderSite G S (u 10) i v)
    (head : HeaderAt G S (u 11) h)
    (run : AcceptRun G V P S ⟨u 2, rs, cost, m₀⟩ old u i v (s.node (hashKey h.prevBlockHash)) 0#64
      s T H e q m)
    (up : T h.prevBlockHash ≠ []) (new : T h.hash = []) (heads : HeaderTree P (growTree T h))
    (low : (T h.prevBlockHash).length + 1 < 2 ^ 31)
    (cheap : 11 * G.fee + (V.total s.count + V.total s.dirty.card) ≤ e) :
    Leads G.p G.lib ⟨0x2da014#64, q, m⟩
      (AcceptGrown G V P S m₀ rs cost old u i v (s.node (hashKey h.prevBlockHash)) s
        (growTree T h) (Function.update (statusOf S s.node) h.hash 16#64) H h
        (e - (11 * G.fee + (V.total s.count + V.total s.dirty.card)))) := by
  obtain ⟨now, pool, fresh, rest, top, thread, ⟨back, chain, header, flags, skip, previous, parent,
    node⟩, store⟩ := run
  have rest' := rest
  obtain ⟨link, thread', frame, spill, away, away₁, away₂, away₃, away₄, away₅⟩ := rest
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := places
  delta acceptRanges at now pool away
  have type : Within S.I (0x55d080#64, 48) := types.blockNode.own
  have size : readLE S.start 0x55d080#64 8 = 120#64 := types.blockNode.read 0 8 120 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  have up' := store.tree.chain h.prevBlockHash
  obtain ⟨lock, free, pointer, nodes, marks, dirty, tree, heads', view, some, few, array, apart,
    apart', off⟩ := store
  go_run
  have was := pool
  have able := now.able
  go_keep pool rt.newObject _ _ _ 120 8 with q₁ heap ⟨made, obj, zeros⟩
  replace pool := pool.cons made was.live
  replace marks := lib.marks_same marks fun s mem => bytes s (List.mem_append_right _ mem)
  replace nodes := lib.nodes_same nodes fun s mem => bytes s (List.mem_append_left _ mem)
  replace view := view.same (heap := heap) (by region) (by region)
  clear zeros bytes was able
  go_run
  have was := pool
  have able := now.able
  go_keep pool leads_initNew rt big math hashes jumps work code types globals with q₂ heap
    ⟨w, d, cap, made', made'', chain', link', hash⟩
  · exact made.ne_zero (by decide)
  replace pool := (pool.cons_stores was able (by region) made').cons_stores was able (by region)
    made''
  replace marks := lib.marks_same marks fun s mem => bytes s (List.mem_append_right _ mem)
  replace nodes := lib.nodes_same nodes fun s mem => bytes s (List.mem_append_left _ mem)
  replace view := view.same (heap := heap) (by region) (by region)
  have before := still
  replace now := now.input pointer
  replace pool := pool.input pointer
  clear bytes was able
  go_run
  refine leads_addNow (i := i) rt lib jumps locks indexes now pool apart' ?_
    (p := readLE S.start (i + 48#64) 8) (f := s.node) (n := s.count) (K := s.dirty)
    (k := hashKey h.hash) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_1 => go_side
  case refine_2 =>
    refine lib.nodes_same nodes fun s mem => pool.same (w := [(q₁ 10, 120)]) ?_ ?_ s
      (List.mem_append_left _ mem) <;> go_side
  case refine_3 =>
    simp only [readMemory]
    refine lib.marks_same marks fun s mem => pool.same (w := [(q₁ 10, 120)]) ?_ ?_ s
      (List.mem_append_right _ mem) <;> go_side
  case refine_4 => simp only [readMemory]
  case refine_19 => exact lock.same (by region)
  case refine_21 =>
    simp only [↓readPut]
    exact (key_same (by region)).trans (hashKey_at hash)
  case refine_22 =>
    clear pool nodes marks
    go_next q₃ heap ⟨lock, ms', hs', pool, news, nodes, marks, apart'⟩
    go_run 52
    have after := now.stores (m' := Btcd.RiscV.storeLE 8 heap
      (u 2 + 18446744073709551520#64) (q₁ 10)) (by region)
    replace after := after.cheaper
      (k' := e - (11 * G.fee + (V.total s.count + V.total s.dirty.card))) (by omega)
    replace nodes := lib.nodes_same nodes fun s mem => pool.same (m' := Btcd.RiscV.storeLE 8 heap
      (u 2 + 18446744073709551520#64) (q₁ 10)) (w := [(u 2 + 18446744073709551520#64, 8)])
      (by region) (by region) s (List.mem_append_left _ mem)
    replace marks := lib.marks_same marks fun s mem => pool.same (m' := Btcd.RiscV.storeLE 8 heap
      (u 2 + 18446744073709551520#64) (q₁ 10)) (w := [(u 2 + 18446744073709551520#64, 8)])
      (by region) (by region) s (List.mem_append_right _ mem)
    replace pool := pool.stores (m' := Btcd.RiscV.storeLE 8 heap
      (u 2 + 18446744073709551520#64) (q₁ 10)) now.able (by region)
    have grow : Extends _ (S.keep _ [(q₁ 10, 120), (w, 32), (d, 8 * cap)]) :=
      extends_more (rs := [(q₁ 10, 112), (w, 32), (d, 8 * cap)]) before after.world.still
        (by region) (List.forall_mem_cons.mpr ⟨by region, List.forall_mem_cons.mpr ⟨by region,
          List.forall_mem_cons.mpr ⟨by region, fun _ mem => (nomatch mem)⟩⟩⟩)
    have part : ∀ r ∈ [(q₁ 10, 120), (w, 32), (d, 8 * cap)], r ∈ [(d, 8 * cap), (w, 32),
        (q₁ 10, 120)] := fun r mem => by simp only [List.mem_cons] at mem ⊢; tauto
    have far : ∀ t ∈ [(q₁ 10, 120), (w, 32), (d, 8 * cap)],
        Away t ((u 2 + 18446744073709551368#64, 248) :: acceptRanges u i v s.array s.room) := by
      delta acceptRanges
      exact List.forall_mem_cons.mpr ⟨by region, List.forall_mem_cons.mpr ⟨by region,
        List.forall_mem_cons.mpr ⟨by region, fun _ mem => (nomatch mem)⟩⟩⟩
    obtain ⟨own, pool', self, finish⟩ := after.own_run (r := u)
      (N := [(q₁ 10, 120), (w, 32), (d, 8 * cap)]) (pc := btcdRV64AcceptHeaderBase)
      (w' := (u 2 + 18446744073709551368#64, 248) :: acceptRanges u i v s.array s.room) pool
      (fun r mem => (after.made r (part r mem)).lasting after.first fun _ mem => (nomatch mem))
      (by delta acceptRanges; region) (by delta acceptRanges; region)
      (fun r mem t one => (far t one r mem).symm)
      fun r mem t one => pool.away r mem t (.tail _ (List.mem_append_left _ (part t one)))
    · refine .done ⟨rfl, [(q₁ 10, 120), (w, 32), (d, 8 * cap)],
        ⟨Function.update s.node (hashKey h.hash) (q₁ 10), s.count + 1, ms', insert (q₁ 10) s.dirty,
          hs', s.array, s.room⟩, ?_, ?_, ?_, extends_keep after.world.still, after.live, ?_,
        ?_, fun K ne => node_of_ne ne, le_rfl, ?_, finish⟩
      all_goals dsimp only [HeaderStore.ranges]
      · exact fun r mem => after.made r (part r mem)
      · refine List.forall_mem_cons.mpr ⟨by region, fun r mem t one =>
          pool.away r mem t (.tail _ (List.mem_append_left _ (part t one)))⟩
      · refine List.forall_mem_cons.mpr ⟨(fresh _ (.head _)).last (after.held _ ?_), fun r mem =>
          ((news r mem).last (pool.held r mem)).trace fun o mem => fresh o (.tail _ mem)⟩
        simp
      · intro K some
        by_cases eq : K = h.hash
        · subst eq
          rw [Function.update_self, statusOf, Function.update_self]
          change readLE (Btcd.RiscV.storeLE _ _ _ _) _ _ = _
          simp only [readMemory]
          rfl
        · rw [Function.update_of_ne eq, statusOf, node_of_ne eq]
          rw [growTree_of_ne eq] at some
          exact (extends_keep after.world.still).status tree some
      · intro x mem
        refine (Finset.mem_insert.mp mem).symm.imp_right fun eq => ⟨?_, Function.update_self ..⟩
        rw [eq, Function.update_self]
      · have more : Extends S (S.keep _ [(q₁ 10, 120), (w, 32), (d, 8 * cap)]) :=
          extends_keep after.world.still
        have other : H ≠ h.hash := fun eq => some (eq ▸ new)
        refine ⟨own, pool', ?_, rest', ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, more.within pointer, ?_, ?_, ?_, ?_, heads, ?_, ?_, few, array, ?_, apart',
            List.forall_mem_cons.mpr ⟨off _ (.head _), fun r mem => (news r mem).off after.first
              fun o mem => off o (.tail _ mem)⟩⟩⟩
        all_goals try (first | with_reducible assumption | simp only [↓readPut, readMemory])
        · intro r mem x hit
          obtain ⟨one, two, three, _⟩ := self r (by
            rcases List.mem_cons.mp mem with rfl | mem
            · simp
            · exact List.mem_append_right _ mem) x hit
          exact ⟨one, two, three, fun _ => ⟨r, mem, hit⟩⟩
        · rw [Function.update_self]
        · exact lock.same (by region)
        · rwa [more.read pointer]
        · simpa only [readMemory] using marks
        · refine (Finset.forall_mem_insert _ _ _).mpr ⟨⟨h.hash, ?_, ?_⟩, fun a mem => ?_⟩
          · rw [growTree_self]
            exact List.cons_ne_nil _ _
          · rw [Function.update_self]
          · obtain ⟨K, known, eq⟩ := dirty a mem
            have ne : K ≠ h.hash := fun eq => known (eq ▸ new)
            exact ⟨K, by rwa [growTree_of_ne ne], by rwa [node_of_ne ne]⟩
        · refine (more.tree tree).push heads' new up (grow.chain chain') (keep_within (.head _)
            |>.part (by region)) ?_
          change readLE (Btcd.RiscV.storeLE _ _ _ _) _ _ = _
          simp only [readMemory]
        · rw [node_of_ne other, growTree_of_ne other]
          exact more.viewIn (view.same (by region) (by region))
        · rwa [growTree_of_ne other]
        · exact fun r mem => (pool.away r mem _ (by simp)).symm
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
