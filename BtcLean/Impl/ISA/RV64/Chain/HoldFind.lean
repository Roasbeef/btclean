import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptParent
import BtcLean.Impl.ISA.RV64.Chain.Go.Weaken
import BtcLean.Impl.ISA.RV64.Chain.HoldCalls

/-!
  # A function that owns the best chain looks for a node

  The map of the block index is in ranges that the function only reads.

  Checked claims:
  * `HoldRun.aside_input`: an input does not meet the ranges of the function.
  * `HoldRun.find`, `HoldRun.findInput`: `LookupNode` returns the node of a hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n ms : List (Word × Nat)} {s : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {g : List (BitVec 8) → Word} {K : Hash256} {r : Word × Nat}

/-- An input does not meet the ranges of the function. -/
theorem HoldRun.aside_input (run : HoldRun G V C S H f n s t l W c depth e q m)
    (own : Within S.I r) : Away r (holdRanges H.i H.v f) :=
  fun u mem x hit other => (run.now.able u mem x other).2.2 (own x hit)

/-- `LookupNode` returns the node of a hash. -/
theorem HoldRun.find (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (code : Linked G.p BtcdIndexRV64.image m) (args : Covered [holdArgs H.sp] f)
    (spill : Owned G.p.readable G.p.writable 8 (holdArgs H.sp)) (deep : G.deep + 512 ≤ depth)
    (own : Within S.I (H.i + 48#64, 8)) (nodes : V.nodes H.base (S.data (H.i + 48#64)) ms g k)
    (kept : ∀ r ∈ ms, r ∈ H.kept) (off : ∀ r ∈ ms, Off G r) (arg : q 10 = H.i)
    (shown : Shown G.p.readable 1 (q 11, 32)) (last : Lasting G m (q 11, 32))
    (away : Away (q 11, 32) (holdRanges H.i H.v f))
    (bytes : ∀ j (lt : j < K.bytes.length), m (q 11 + BitVec.ofNat 64 j) = K.bytes[j].toBitVec)
    (link : (q 1).toNat % 2 = 0)
    (next : HoldGoes G V C S H f n s t l W c depth e m (q 1) (fun q => q 10 = g (hashKey K))
      post) : Leads G.p G.lib ⟨btcdRV64IndexLookupBase, q, m⟩ post := by
  have object := run.site.object
  have top := run.top
  have free := run.index.free
  obtain ⟨state, readers, wait⟩ := run.index.lock
  simp only [BitVec.add_assoc, addLiterals] at readers wait
  obtain ⟨one, two, three, far⟩ := run.fixed args
  have apart := List.pairwise_cons.mp run.apart
  have second : Apart (H.i + 24#64, 24) (H.v, 32) := apart.1 _ (.tail _ (.head _))
  have sub : Covered [(q 2 + 8#64, 16), (q 10 + 40#64, 4)]
      [holdArgs H.sp, (H.i + 24#64, 24), (H.v, 4)] := by rw [top, arg]; region
  have still := run.now.world.still
  have more : Extends S (S.keep m ((q 11, 32) :: ms)) := extends_keep still
  have lasts : ∀ r ∈ (q 11, 32) :: ms, Lasting G m r := List.forall_mem_cons.mpr ⟨last,
    fun r mem => (off r mem).lasting (run.now.held r (List.mem_append_right _ (kept r mem)))⟩
  have wide {r : Word × Nat} (mem : r ∈ [(q 2 + 8#64, 16), (q 10 + 40#64, 4)]) :
      ∃ u ∈ holdRanges H.i H.v f, Part r u := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · obtain ⟨u, one, part⟩ := args _ (.head _)
      refine ⟨u, .tail _ (.tail _ (.tail _ one)), Part.trans ?_ part⟩
      rw [top]
      region
    · refine ⟨_, .head _, ?_⟩
      rw [arg]
      region
  have ready := (run.start (qs := []) (ks := []) (rs := [(q 2 + 8#64, 16), (q 10 + 40#64, 4)])
    (d := G.deep + 48) (k := 0) link args (by rw [top, arg]; region) (fun _ mem => nomatch mem)
    (fun _ mem => nomatch mem) (by omega) (Nat.zero_le _) (by rw [top, arg]; go_separate)).keep
      lasts fun r mem u at_ x hit other => by
        obtain ⟨w, inside, part⟩ := wide mem
        rcases List.mem_cons.mp at_ with rfl | at_
        · exact away w inside x other (part x hit)
        · exact run.clear u (kept u at_) w inside x other (part x hit)
  have table : IndexAt G V (S.keep m ((q 11, 32) :: ms)) (q 10) g k := by
    rw [arg]
    refine ⟨object.toShown, more.within own, ms, ?_, fun r mem => keep_within (.tail _ mem)⟩
    rw [more.read own]
    exact lib.nodes_same nodes fun r mem => run.quiet r (kept r mem)
  refine run.call lib coins args (rs := [(q 2 + 8#64, 16), (q 10 + 40#64, 4)]) (k := 0)
    (leads_btcdFindNode lib code (ready.input (keep_within (.head _))) (by rw [top]; region)
      (by rw [arg]; region) (by rw [arg]; exact readers) table shown bytes) sub
    (fun q' heap spares out => ?_) (Nat.zero_le _)
    fun q heap out run spares frozen => next q heap out.1 run spares frozen
  rw [top, arg] at spares
  rw [arg] at out
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [readMemory]
  · rw [BitVec.add_assoc]
    exact out.2
  · simp only [readMemory]
  · simp only [readMemory]

/-- The same for a hash that is an input. -/
theorem HoldRun.findInput (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (code : Linked G.p BtcdIndexRV64.image m) (args : Covered [holdArgs H.sp] f)
    (spill : Owned G.p.readable G.p.writable 8 (holdArgs H.sp)) (deep : G.deep + 512 ≤ depth)
    (own : Within S.I (H.i + 48#64, 8)) (nodes : V.nodes H.base (S.data (H.i + 48#64)) ms g k)
    (kept : ∀ r ∈ ms, r ∈ H.kept) (off : ∀ r ∈ ms, Off G r) (arg : q 10 = H.i)
    (text : Text G S (q 11) K.bytes) (link : (q 1).toNat % 2 = 0)
    (next : HoldGoes G V C S H f n s t l W c depth e m (q 1) (fun q => q 10 = g (hashKey K))
      post) : Leads G.p G.lib ⟨btcdRV64IndexLookupBase, q, m⟩ post := by
  obtain ⟨shown, last, bytes⟩ := run.known text
  have input := text.own
  rw [K.2] at input
  exact run.find lib coins code args spill deep own nodes kept off arg shown last
    (run.aside_input input) bytes link next

end BtcLean.Impl.ISA.RV64.Chain
