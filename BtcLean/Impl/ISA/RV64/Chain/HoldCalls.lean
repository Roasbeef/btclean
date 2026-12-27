import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdViewRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdIndexRead
import BtcLean.Impl.ISA.RV64.Chain.BtcdViewNow
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockLibrary
import BtcLean.Impl.ISA.RV64.Chain.HoldRun

/-!
  # Calls in a reorganization that keep the best chain

  Checked claims:
  * `HoldRun.last`: calls can treat the view as an input.
  * `HoldRun.tip`: `Tip` returns the last node of the best chain.
  * `HoldRun.status`: `NodeStatus` returns the status of a node.
  * `HoldRun.known`: a hash of an input is known during the whole run.
  * `HoldRun.equal`: `memequal` compares a hash of an input with another hash.
  * `HoldRun.equalText`: it compares the hashes of two inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop}

/-- The function goes on behind a call. The best chain has not changed. -/
abbrev HoldGoes (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (f n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (depth e : Nat) (m : Memory) (at_ : Word)
    (out : (Nat → Word) → Prop) (post : State → Prop) : Prop :=
  ∀ q heap, out q → HoldRun G V C S H f n s t l W c depth e q heap →
    Spares f [holdArgs H.sp] m heap → Frozen G.p m heap →
    Leads G.p G.lib ⟨at_, q, heap⟩ post

/-- The view of the best chain and its array last. -/
theorem HoldRun.last (run : HoldRun G V C S H f n s t l W c depth e q m) :
    ∀ r ∈ [(H.v + 8#64, 24), (s.array, 8 * s.room)], Lasting G m r :=
  List.forall_mem_cons.mpr ⟨(run.off.part (by region)).lasting ((run.now.held (H.v, 32)
    (List.mem_append_left _ (.tail _ (.tail _ (.head _))))).part (by region)),
      List.forall_mem_singleton.mpr ((run.index.off _ (.head _)).lasting
        (run.pool.held _ (.head _)))⟩

/-- `Tip` returns the last node of the best chain. -/
theorem HoldRun.tip (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (code : Linked G.p BtcdViewRV64.image m) (args : Covered [holdArgs H.sp] f)
    (spill : Owned G.p.readable G.p.writable 8 (holdArgs H.sp)) (deep : G.deep + 512 ≤ depth)
    (arg : q 10 = H.v) (link : (q 1).toNat % 2 = 0)
    (next : HoldGoes G V C S H f n s t l W c depth e m (q 1) (fun q => q 10 = t) post) :
    Leads G.p G.lib ⟨btcdRV64ViewTipBase, q, m⟩ post := by
  have object := run.site.object'
  have top := run.top
  have free := run.index.free
  have lock := run.index.lock
  obtain ⟨one, two, three, far⟩ := run.fixed args
  have apart := List.pairwise_cons.mp run.apart
  have second : Apart (H.i + 24#64, 24) (H.v, 32) := apart.1 _ (.tail _ (.head _))
  have sub : Covered [(q 2 + 8#64, 8), (q 10, 4)]
      [holdArgs H.sp, (H.i + 24#64, 24), (H.v, 4)] := by rw [top, arg]; region
  refine run.call lib coins args (rs := [(q 2 + 8#64, 8), (q 10, 4)]) (k := 0)
    (leads_tipNow (p := s.array) (cap := s.room) (l := l) code (run.start
      (qs := [(q 10 + 8#64, 24)]) (ks := [(s.array, 8 * s.room)]) link args
      (by rw [top, arg]; region) (by rw [arg]; region) (by simp [BestStore.ranges]) (by omega)
      (Nat.zero_le _) (by rw [top, arg]; go_separate))
      (by rw [top]; region)
      (by rw [arg]; exact object) run.index.array (by rw [arg]; exact free)
      (by rw [arg]; exact run.index.view) (by rw [arg]; exact run.last)) sub
    (fun q heap spares out => ⟨?_, by rw [← arg]; exact out.2⟩) (Nat.zero_le _)
    fun q heap out run spares frozen => next q heap out.1 run spares frozen
  rw [top, arg] at spares
  exact lock.same (by region)

/-- `NodeStatus` returns the status of a node. -/
theorem HoldRun.status (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (code : Linked G.p BtcdIndexRV64.image m) (args : Covered [holdArgs H.sp] f)
    (deep : G.deep + 512 ≤ depth) (arg : q 10 = H.i) (mem : (q 11 + 112#64, 1) ∈ s.status)
    (link : (q 1).toNat % 2 = 0)
    (next : HoldGoes G V C S H f n s t l W c depth e m (q 1) (fun q' => q' 10 = W (q 11)) post) :
    Leads G.p G.lib ⟨btcdRV64IndexStatusBase, q, m⟩ post := by
  have object := run.site.object
  have top := run.top
  have free := run.index.free
  obtain ⟨state, readers, wait⟩ := run.index.lock
  have value := run.index.status _ mem
  simp only [BitVec.add_assoc, addLiterals] at readers wait
  obtain ⟨one, two, three, far⟩ := run.fixed args
  have apart := List.pairwise_cons.mp run.apart
  have second : Apart (H.i + 24#64, 24) (H.v, 32) := apart.1 _ (.tail _ (.head _))
  have sub : Covered [(q 2 + 8#64, 16), (q 10 + 40#64, 4)]
      [holdArgs H.sp, (H.i + 24#64, 24), (H.v, 4)] := by rw [top, arg]; region
  refine run.call lib coins args (rs := [(q 2 + 8#64, 16), (q 10 + 40#64, 4)]) (k := 0)
    (leads_statusNow code (run.start (qs := []) (ks := [(q 11 + 112#64, 1)]) link args
      (by rw [top, arg]; region) (fun _ mem => nomatch mem) (by
        simpa using BestStore.rest_sub (BestStore.rest_status mem)) (by omega) (Nat.zero_le _)
      (by rw [top, arg]; go_separate)) (by rw [arg]; region) (by rw [arg]; exact readers)
      (by rw [arg]; exact object.toShown) (run.index.bytes _ mem).toShown) sub
    (fun q' heap spares out => ?_) (Nat.zero_le _)
    fun q heap out run spares frozen => next q heap (out.1.trans value) run spares frozen
  rw [top, arg] at spares
  rw [arg] at out
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [readMemory]
  · rw [BitVec.add_assoc]
    exact out.2
  · simp only [readMemory]
  · simp only [readMemory]

/-- A hash of an input is known during the whole run. -/
theorem HoldRun.known (run : HoldRun G V C S H f n s t l W c depth e q m) {a : Word}
    {h : Hash256} (text : Text G S a h.bytes) : Shown G.p.readable 1 (a, 32) ∧
      Lasting G m (a, 32) ∧ ∀ k (lt : k < h.bytes.length),
        m (a + BitVec.ofNat 64 k) = h.bytes[k].toBitVec := by
  have own := text.own
  have shown := text.shown
  have value := text.value
  refine ⟨by rwa [h.2] at shown, run.now.world.lasting (by rwa [h.2] at own), fun k lt => ?_⟩
  exact (run.now.world.still _ (own _ (hits_offset lt))).trans (value k lt)

/-- `memequal` compares a hash of an input with another hash. -/
theorem HoldRun.equal (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (blocks : BlockLibrary G)
    (args : Covered [holdArgs H.sp] f) (deep : G.deep + 512 ≤ depth) (h h' : Hash256)
    (one : Text G S (q 10) h.bytes) (shown : Shown G.p.readable 1 (q 11, 32))
    (last : Lasting G m (q 11, 32)) (bytes : ∀ k (lt : k < h'.bytes.length),
      m (q 11 + BitVec.ofNat 64 k) = h'.bytes[k].toBitVec)
    (size : q 12 = 32#64) (link : (q 1).toNat % 2 = 0)
    (next : HoldGoes G V C S H f n s t l W c depth e m (q 1)
      (fun q => q 10 = if h = h' then 1#64 else 0#64) post) :
    Leads G.p G.lib ⟨0x12570#64, q, m⟩ post := by
  have free := run.index.free
  have lock := run.index.lock
  have still := run.now.world.still
  have more : Extends S (S.keep m [(q 11, 32)]) := extends_keep still
  have none : Covered [] f := fun _ mem => nomatch mem
  have ready : Ready G S q m [] [] G.deep 0 := (run.start (rs := []) (qs := []) (ks := []) link
    args (fun _ mem => nomatch mem) (fun _ mem => nomatch mem) (fun _ mem => nomatch mem)
    (by omega) (Nat.zero_le _) trivial)
  have two : Text G (S.keep m [(q 11, 32)]) (q 11) h'.bytes :=
    ⟨by rw [h'.2]; exact shown, by rw [h'.2]; exact keep_within (.head _), bytes⟩
  refine run.call lib coins args (rs := []) (k := 0) (blocks.texts h.bytes h'.bytes
    (ready.keep (List.forall_mem_singleton.mpr last) fun _ mem => nomatch mem)
    (by rw [h.2]; exact size) (by rw [h.2]; decide) (more.text one) two (by rw [h.2, h'.2]))
    (fun _ mem => nomatch mem) (fun q heap spares _ => ⟨lock.same (by region), ?_⟩) (Nat.zero_le _)
    fun q heap out run spares frozen => next q heap ?_ run spares frozen
  · simp only [readMemory]
  · refine out.trans ?_
    exact if_congr Subtype.ext_iff.symm rfl rfl

/-- `memequal` compares the hashes of two inputs. -/
theorem HoldRun.equalText (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (blocks : BlockLibrary G)
    (args : Covered [holdArgs H.sp] f) (deep : G.deep + 512 ≤ depth) {h h' : Hash256}
    (one : Text G S (q 10) h.bytes) (two : Text G S (q 11) h'.bytes)
    (size : q 12 = 32#64) (link : (q 1).toNat % 2 = 0)
    (next : HoldGoes G V C S H f n s t l W c depth e m (q 1)
      (fun q => q 10 = if h = h' then 1#64 else 0#64) post) :
    Leads G.p G.lib ⟨0x12570#64, q, m⟩ post := by
  obtain ⟨shown, last, bytes⟩ := run.known two
  exact run.equal lib coins blocks args deep h h' one shown last bytes size link next

end BtcLean.Impl.ISA.RV64.Chain
