import BtcLean.Impl.ISA.BlockImages.BtcdIndexAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdViewAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdIndexRead
import BtcLean.Impl.ISA.X86.Chain.BtcdViewNow
import BtcLean.Impl.ISA.X86.Chain.Go.BlockLibrary
import BtcLean.Impl.ISA.X86.Chain.HoldCall

/-!
  # Calls in a reorganization that keep the best chain on x86-64

  Checked claims:
  * `HoldCall.tip`: `Tip` returns the last node of the best chain.
  * `HoldCall.status`: `NodeStatus` returns the status of a node.
  * `HoldCall.equal`: `memequal` compares a hash of an input with another hash.
  * `HoldCall.equalText`: `memequal` compares the hashes of two inputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Extends Given IndexView Lasting Text extends_keep
  keep_within)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {g : Flags} {m : Memory}
  {post : State → Prop}

/-- The function goes on behind a call. The best chain has not changed. -/
abbrev HoldGoes (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (f n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (depth e : Nat) (m : Memory) (fs : Word)
    (out : (Nat → Word) → Prop) (post : State → Prop) : Prop :=
  ∀ q g heap, out q → HoldRun G V C S H f n s t l W c depth e q heap →
    Spares f [holdArgs H.sp] m heap → Frozen (user G.p) m heap →
    Leads G.p G.lib ⟨readLE m H.sp 8, q, g, heap, fs⟩ post

/-- The view of the best chain and its array last. -/
theorem HoldCore.last (run : HoldCore G V C S H f n s t l W c depth e m) :
    ∀ r ∈ [(H.v + 8#64, 24), (s.array, 8 * s.room)], Lasting G.base m r :=
  List.forall_mem_cons.mpr ⟨(run.off.part (by region)).lasting ((run.now.held (H.v, 32)
    (List.mem_append_left _ (.tail _ (.tail _ (.head _))))).part (by region)),
      List.forall_mem_singleton.mpr ((run.index.off _ (.head _)).lasting
        (run.pool.held _ (.head _)))⟩

/-- `Tip` returns the last node of the best chain. -/
theorem HoldCall.tip (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (code : Linked G.p BtcdViewAMD64.image m) (args : Covered [holdArgs H.sp] f)
    (spill : Owned (reads G.p) (writes G.p) 8 (holdArgs H.sp)) (deep : G.deep + 512 ≤ depth)
    (arg : q 0 = H.v)
    (next : HoldGoes G V C S H f n s t l W c depth e m fs (fun q => q 0 = t) post) :
    Leads G.p G.lib ⟨btcdAMD64ViewTipBase, q, g, m, fs⟩ post := by
  have object : Owned (reads G.p) (writes G.p) 8 (H.v, 32) := run.site.object'
  have array : Owned (reads G.p) (writes G.p) 8 (s.array, 8 * s.room) := run.index.array
  have top := run.regs.top
  have free := run.index.free
  have lock := run.index.lock
  obtain ⟨one, two, three, far⟩ := run.fixed args
  have apart := List.pairwise_cons.mp run.apart
  have second : Apart (H.i + 24#64, 24) (H.v, 32) := apart.1 _ (.tail _ (.head _))
  have sub : Covered [(q 4 + 8#64, 8), (q 0, 4)]
      [holdArgs H.sp, (H.i + 24#64, 24), (H.v, 4)] := by rw [top, arg]; region
  refine run.call lib coins args (rs := [(q 4 + 8#64, 8), (q 0, 4)]) (k := 0)
    (leads_tipNow (p := s.array) (cap := s.room) (l := l) code (run.start
      (qs := [(q 0 + 8#64, 24)]) (ks := [(s.array, 8 * s.room)]) args
      (by rw [top, arg]; region) (by rw [arg]; region) (by simp [BestStore.ranges])
      (by rw [top, arg]; region) (by omega) (Nat.zero_le _) (by rw [top, arg]; go_separate))
      (by rw [top]; region)
      (by rw [arg]; exact object) array (by rw [arg]; exact free)
      (by rw [arg]; exact run.index.view) (by rw [arg]; exact HoldCore.last run.toHoldRun)) sub
    (fun q heap spares out => ⟨?_, by rw [← arg]; exact out.2⟩) (Nat.zero_le _)
    fun q g heap out run spares frozen => next q g heap out.1 run spares frozen
  rw [top, arg] at spares
  exact lock.same (by region)

/-- `NodeStatus` returns the status of a node. -/
theorem HoldCall.status (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (code : Linked G.p BtcdIndexAMD64.image m) (args : Covered [holdArgs H.sp] f)
    (deep : G.deep + 512 ≤ depth) (arg : q 0 = H.i) (mem : (q 3 + 112#64, 1) ∈ s.status)
    (next : HoldGoes G V C S H f n s t l W c depth e m fs (fun q' => q' 0 = W (q 3)) post) :
    Leads G.p G.lib ⟨btcdAMD64IndexStatusBase, q, g, m, fs⟩ post := by
  have object : Owned (reads G.p) (writes G.p) 8 (H.i, 64) := run.site.object
  have byte : Owned (reads G.p) (writes G.p) 1 (q 3 + 112#64, 1) := run.index.bytes _ mem
  have top := run.regs.top
  have free := run.index.free
  obtain ⟨state, readers, wait⟩ := run.index.lock
  have value := run.index.status _ mem
  simp only [BitVec.add_assoc, addLiterals] at readers wait
  obtain ⟨one, two, three, far⟩ := run.fixed args
  have apart := List.pairwise_cons.mp run.apart
  have second : Apart (H.i + 24#64, 24) (H.v, 32) := apart.1 _ (.tail _ (.head _))
  have sub : Covered [(q 4 + 8#64, 16), (q 0 + 40#64, 4)]
      [holdArgs H.sp, (H.i + 24#64, 24), (H.v, 4)] := by rw [top, arg]; region
  refine run.call lib coins args (rs := [(q 4 + 8#64, 16), (q 0 + 40#64, 4)]) (k := 0)
    (leads_statusNow code (run.start (qs := []) (ks := [(q 3 + 112#64, 1)]) args
      (by rw [top, arg]; region) (fun _ mem => nomatch mem) (by
        simpa using BestStore.rest_sub (BestStore.rest_status mem)) (by rw [top, arg]; region)
      (by omega) (Nat.zero_le _)
      (by rw [top, arg]; go_separate)) (by rw [arg]; region) (by rw [arg]; exact readers)
      byte.toShown) sub
    (fun q' heap spares out => ?_) (Nat.zero_le _)
    fun q g heap out run spares frozen => next q g heap (out.1.trans value) run spares frozen
  rw [top, arg] at spares
  rw [arg] at out
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [readMemory]
  · rw [BitVec.add_assoc]
    exact out.2
  · simp only [readMemory]
  · simp only [readMemory]

/-- A hash of an input is known during the whole run. -/
theorem HoldCore.known (run : HoldCore G V C S H f n s t l W c depth e m) {a : Word}
    {h : Hash256} (text : Text G.base S a h.bytes) : Shown (reads G.p) 1 (a, 32) ∧
      Lasting G.base m (a, 32) ∧ ∀ k (lt : k < h.bytes.length),
        m (a + BitVec.ofNat 64 k) = h.bytes[k].toBitVec := by
  have own := text.own
  have shown := text.shown
  have value := text.value
  refine ⟨by rwa [h.2] at shown, run.now.world.lasting (by rwa [h.2] at own), fun k lt => ?_⟩
  exact (run.now.world.still _ (own _ (hits_offset lt))).trans (value k lt)

/-- `memequal` compares a hash of an input with another hash. -/
theorem HoldCall.equal (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (blocks : BlockLibrary G)
    (args : Covered [holdArgs H.sp] f) (deep : G.deep + 512 ≤ depth) (h h' : Hash256)
    (one : Text G.base S (q 0) h.bytes) (shown : Shown (reads G.p) 1 (q 3, 32))
    (last : Lasting G.base m (q 3, 32)) (bytes : ∀ k (lt : k < h'.bytes.length),
      m (q 3 + BitVec.ofNat 64 k) = h'.bytes[k].toBitVec) (size : q 1 = 32#64)
    (next : HoldGoes G V C S H f n s t l W c depth e m fs
      (fun q => (q 0).setWidth 8 = if h = h' then 1#8 else 0#8) post) :
    Leads G.p G.lib ⟨0x4037a0#64, q, g, m, fs⟩ post := by
  have free := run.index.free
  have lock := run.index.lock
  have still := run.now.world.still
  have more : Extends S (S.keep m [(q 3, 32)]) := extends_keep still
  have none {v : List (Word × Nat)} : Covered [] v := fun _ mem => nomatch mem
  have ready : Ready G S q m [] [] G.deep 0 := (run.start (rs := []) (qs := []) (ks := [])
    args none none (fun _ mem => nomatch mem) (fun _ mem => nomatch mem)
    (by omega) (Nat.zero_le _) trivial)
  have two : Text G.base (S.keep m [(q 3, 32)]) (q 3) h'.bytes :=
    ⟨by rw [h'.2]; exact shown, by rw [h'.2]; exact keep_within (.head _), bytes⟩
  refine run.call lib coins args (rs := []) (k := 0) (blocks.texts h.bytes h'.bytes
    (ready.keep (List.forall_mem_singleton.mpr last) fun _ mem => nomatch mem)
    (by rw [h.2]; exact size) (by rw [h.2]; decide) (more.text one) two (by rw [h.2, h'.2]))
    none (fun q heap spares _ => ⟨lock.same (by region), ?_⟩) (Nat.zero_le _)
    fun q g heap out run spares frozen => next q g heap ?_ run spares frozen
  · simp only [readMemory]
  · refine out.trans ?_
    exact if_congr Subtype.ext_iff.symm rfl rfl

/-- `memequal` compares the hashes of two inputs. -/
theorem HoldCall.equalText (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (blocks : BlockLibrary G)
    (args : Covered [holdArgs H.sp] f) (deep : G.deep + 512 ≤ depth) {h h' : Hash256}
    (one : Text G.base S (q 0) h.bytes) (two : Text G.base S (q 3) h'.bytes) (size : q 1 = 32#64)
    (next : HoldGoes G V C S H f n s t l W c depth e m fs
      (fun q => (q 0).setWidth 8 = if h = h' then 1#8 else 0#8) post) :
    Leads G.p G.lib ⟨0x4037a0#64, q, g, m, fs⟩ post := by
  obtain ⟨shown, last, bytes⟩ := HoldCore.known run.toHoldRun two
  exact run.equal lib coins blocks args deep h h' one shown last bytes size next

end BtcLean.Impl.ISA.X86.Chain
