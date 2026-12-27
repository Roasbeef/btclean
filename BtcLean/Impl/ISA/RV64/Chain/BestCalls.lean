import BtcLean.Impl.ISA.RV64.Chain.BestNext
import BtcLean.Impl.ISA.RV64.Chain.BtcdIndexRead
import BtcLean.Impl.ISA.RV64.Chain.BtcdViewNow
import BtcLean.Impl.ISA.RV64.Chain.Go.BigLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.RV64.Chain.Go.Compare

/-!
  # Calls of connectBestChain that read the best chain

  Checked claims:
  * `BestRun.tip`: `Tip` returns the last node of the best chain.
  * `BestRun.fork`: `FindFork` returns the last common node of the best chain and of the
    chain of the block.
  * `BestRun.status`: `NodeStatus` returns the status of a node.
  * `BestRun.equal`: `memequal` compares two hashes.
  * `BestRun.compare`: `Cmp` compares the total work of two chains.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {A : Activation}
  {old : List (Word × Nat)} {u q : Nat → Word} {i v t : Word} {s : BestStore}
  {l a : List BlockHeader} {W : Word → Word} {c : CoinState} {depth e : Nat} {m : Memory}
  {post : State → Prop}

/-- The function goes on behind a call. The local variables have not changed. -/
abbrev BestGoes (G : Program) (V : IndexView) (C : CoinView) (S : Given) (A : Activation)
    (old : List (Word × Nat)) (u : Nat → Word) (i v : Word) (s : BestStore) (t : Word)
    (l : List BlockHeader) (W : Word → Word) (c : CoinState) (depth e : Nat) (m : Memory)
    (at_ : Word) (out : (Nat → Word) → Prop) (post : State → Prop) : Prop :=
  ∀ q heap, out q → BestRun G V C S A old u i v s t l W c depth e q heap →
    Same (u 2 + 18446744073709551384#64, 232) m heap → Frozen G.p m heap →
    Leads G.p G.lib ⟨at_, q, heap⟩ post

/-- `Tip` returns the last node of the best chain. -/
theorem BestRun.tip (run : BestRun G V C S A old u i v s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10))
    (code : Linked G.p BtcdViewRV64.image m) (deep : G.deep + 512 ≤ depth) (arg : q 10 = v)
    (link : (q 1).toNat % 2 = 0)
    (next : BestGoes G V C S A old u i v s t l W c depth e m (q 1) (fun q => q 10 = t) post) :
    Leads G.p G.lib ⟨btcdRV64ViewTipBase, q, m⟩ post := by
  have rest := run.rest
  obtain ⟨_, _, site, off, frame, spill, away, away₁, away₂, away₃⟩ := id rest
  delta bestRanges at away
  have object := site.object'
  have top := run.top
  have free := run.index.free
  have lock := run.index.lock
  have part := run.pool.sub (ks := [(s.array, 8 * s.room)])
    (by simp [BestStore.ranges])
  subst arg
  refine run.call lib coins (rs := [(q 2 + 8#64, 8), (q 10, 4)]) (k := 0)
    (leads_tipNow (p := s.array) (cap := s.room) (l := l) code
      (run.now.ready_pool (qs := [(q 10 + 8#64, 24)]) part (fun _ _ => rfl) link run.top
        run.thread ?_ ?_ ?_ ?_ (Nat.zero_le _) ?_) ?_ object run.index.array free run.index.view
      run.last) ?_ (fun q heap spares out => ⟨?_, out.2⟩) (Nat.zero_le _)
    fun q heap out run same frozen => next q heap out.1 run same frozen
  · rw [top]; region
  · rw [top]; region
  · region
  · omega
  · rw [top]; go_separate
  · rw [top]; region
  · rw [top]; region
  · rw [top] at spares
    exact lock.same (by region)

/-- `FindFork` returns the last common node of the best chain and of the chain of the
block. -/
theorem BestRun.fork (run : BestRun G V C S A old u i v s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10))
    (code : Linked G.p BtcdViewRV64.image m) (deep : G.deep + 512 ≤ depth) (arg : q 10 = v)
    (chain : ChainAt G S (q 11) a) (link : (q 1).toNat % 2 = 0)
    (next : BestGoes G V C S A old u i v s t l W c depth e m (q 1)
      (fun q' => ∃ k, ForkAt S (q 11) a t l k ∧ q' 10 = back S (q 11) (a.length - k)) post) :
    Leads G.p G.lib ⟨btcdRV64ViewForkBase, q, m⟩ post := by
  obtain ⟨_, _, site, off, frame, spill, away, away₁, away₂, away₃⟩ := run.rest
  delta bestRanges at away
  have object := site.object'
  have top := run.top
  have free := run.index.free
  have lock := run.index.lock
  have part := run.pool.sub (ks := [(s.array, 8 * s.room)])
    (by simp [BestStore.ranges])
  subst arg
  refine run.call lib coins (rs := [(q 2 + 8#64, 16), (q 10, 4)]) (k := 0)
    (leads_forkNow (p := s.array) (cap := s.room) (l := l) code
      (run.now.ready_pool (qs := [(q 10 + 8#64, 24)]) part (fun _ _ => rfl) link run.top
        run.thread ?_ ?_ ?_ ?_ (Nat.zero_le _) ?_) ?_ object run.index.array free run.index.view
      run.last chain) ?_ (fun q heap spares out => ⟨?_, out.2⟩) (Nat.zero_le _)
    fun q heap out run same frozen => next q heap out.1 run same frozen
  · rw [top]; region
  · rw [top]; region
  · region
  · omega
  · rw [top]; go_separate
  · rw [top]; region
  · rw [top]; region
  · rw [top] at spares
    exact lock.same (by region)

/-- `NodeStatus` returns the status of a node. -/
theorem BestRun.status (run : BestRun G V C S A old u i v s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10))
    (code : Linked G.p BtcdIndexRV64.image m) (deep : G.deep + 512 ≤ depth) (arg : q 10 = i)
    (mem : (q 11 + 112#64, 1) ∈ s.status) (link : (q 1).toNat % 2 = 0)
    (next : BestGoes G V C S A old u i v s t l W c depth e m (q 1) (fun q' => q' 10 = W (q 11))
      post) : Leads G.p G.lib ⟨btcdRV64IndexStatusBase, q, m⟩ post := by
  obtain ⟨_, _, site, off, frame, spill, away, away₁, away₂, away₃⟩ := run.rest
  delta bestRanges at away
  have object := site.object
  have top := run.top
  have free := run.index.free
  obtain ⟨state, readers, wait⟩ := run.index.lock
  have byte := run.index.bytes _ mem
  have value := run.index.status _ mem
  simp only [BitVec.add_assoc, addLiterals] at readers wait
  have part := run.pool.sub (ks := [(q 11 + 112#64, 1)]) (by
    simpa using BestStore.rest_sub (BestStore.rest_status mem))
  subst arg
  refine run.call lib coins (rs := [(q 2 + 8#64, 16), (q 10 + 40#64, 4)]) (k := 0)
    (leads_statusNow code (run.now.ready_pool (qs := []) part (fun _ _ => rfl) link run.top
      run.thread ?_ ?_ (fun _ mem => nomatch mem) ?_ (Nat.zero_le _) ?_) ?_ ?_ ?_ ?_) ?_
    (fun q heap spares out => ⟨?_, ?_⟩) (Nat.zero_le _)
    fun q heap out run same frozen => next q heap (out.1.trans value) run same frozen
  · rw [top]; region
  · rw [top]; region
  · omega
  · rw [top]; go_separate
  · region
  · exact readers
  · region
  · region
  · rw [top]; region
  · rw [top] at spares
    refine ⟨?_, ?_, ?_⟩
    · simp only [readMemory]
    · rw [BitVec.add_assoc]
      exact out.2
    · simp only [readMemory]
  · rw [top] at spares
    simp only [readMemory]

/-- `memequal` compares two hashes. -/
theorem BestRun.equal (run : BestRun G V C S A old u i v s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10)) (blocks : BlockLibrary G)
    (deep : G.deep + 512 ≤ depth) (H H' : Hash256) (one : Text G S (q 10) H.bytes)
    (two : Text G S (q 11) H'.bytes) (size : q 12 = 32#64) (link : (q 1).toNat % 2 = 0)
    (next : BestGoes G V C S A old u i v s t l W c depth e m (q 1)
      (fun q => q 10 = if H = H' then 1#64 else 0#64) post) :
    Leads G.p G.lib ⟨0x12570#64, q, m⟩ post := by
  have free := run.index.free
  have lock := run.index.lock
  refine run.call lib coins (rs := []) (k := 0) (blocks.texts H.bytes H'.bytes
    (run.now.ready (rs := []) (fun _ _ => rfl) link run.top run.thread (fun _ mem => nomatch mem)
      (fun _ mem => nomatch mem) (fun _ mem => nomatch mem) (by omega) (Nat.zero_le _) trivial)
    (by rw [H.2]; exact size) (by rw [H.2]; decide) one two (by rw [H.2, H'.2]))
    (fun _ mem => nomatch mem) (fun q heap spares _ => ⟨lock.same (by region), ?_⟩) (Nat.zero_le _)
    fun q heap out run same frozen => next q heap ?_ run same frozen
  · simp only [readMemory]
  · refine out.trans ?_
    exact if_congr Subtype.ext_iff.symm rfl rfl

/-- `Cmp` compares the total work of two chains. -/
theorem BestRun.compare {d d' : Word} {len cap len' cap' : Nat} {x y : Nat}
    (run : BestRun G V C S A old u i v s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C (u 10)) (big : BigLibrary G) (deep : G.deep + 512 ≤ depth)
    (one : BigAt G S (q 10) d len cap x) (two : BigAt G S (q 11) d' len' cap' y)
    (link : (q 1).toNat % 2 = 0)
    (next : BestGoes G V C S A old u i v s t l W c depth e m (q 1)
      (fun q => q 10 = orderWord x y) post) : Leads G.p G.lib ⟨0x116d68#64, q, m⟩ post := by
  obtain ⟨_, _, site, off, frame, spill, away, away₁, away₂, away₃⟩ := run.rest
  delta bestRanges at away
  have top := run.top
  have free := run.index.free
  have lock := run.index.lock
  have still := run.now.world.still
  refine run.call lib coins (rs := [(q 2 + 8#64, 16)]) (k := 0) (big.cmp S q m d d' len cap len'
    cap' x y ((run.now.ready (rs := [(q 2 + 8#64, 16)]) (qs := []) (fun _ _ => rfl) link run.top
      run.thread ?_ ?_ (fun _ mem => nomatch mem) (by omega) (Nat.zero_le _) ⟨?_, trivial⟩).inputs
        ?_) one.shown one.words two.shown two.words
          (one.value.same (same_still (fun _ _ => rfl) still one.own)
            (same_still (fun _ _ => rfl) still one.inner))
          (two.value.same (same_still (fun _ _ => rfl) still two.own)
            (same_still (fun _ _ => rfl) still two.inner)))
    ?_ (fun q heap spares _ => ⟨?_, ?_⟩) (Nat.zero_le _)
    fun q heap out run same frozen => next q heap out run same frozen
  · rw [top]; region
  · rw [top]; region
  · exact fun _ mem => nomatch mem
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨one.own, one.inner, two.own, two.inner⟩
  · rw [top]; region
  · rw [top] at spares
    exact lock.same (by region)
  · rw [top] at spares
    simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain
