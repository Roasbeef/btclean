import BtcLean.Impl.ISA.RV64.Chain.BtcdIndexHave
import BtcLean.Impl.ISA.RV64.Chain.HoldFind

/-!
  # A function that owns the best chain asks whether the database has a block

  Checked claims:
  * `HoldRun.stored`: `HaveBlock` returns bit 0 of the status of the node with this hash. It
    returns no if there is no such node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n ms : List (Word × Nat)} {s : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {g : List (BitVec 8) → Word} {K : Hash256}

/-- The answer of `HaveBlock` for the node at `x`. -/
def haveWord (W : Word → Word) (x : Word) : Word := if x = 0#64 then 0#64 else dataWord (W x)

/-- `HaveBlock` says whether the database has the block with a hash. -/
theorem HoldRun.stored (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (look : IndexLook G V)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdIndexRV64.image m)
    (args : Covered [(H.sp + 8#64, 16)] f)
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 8#64, 16)) (deep : G.deep + 48 ≤ depth)
    (own : Within S.I (H.i + 48#64, 8)) (nodes : V.nodes H.base (S.data (H.i + 48#64)) ms g k)
    (kept : ∀ r ∈ ms, r ∈ H.kept) (off : ∀ r ∈ ms, Off G r) (arg : q 10 = H.i)
    (text : Text G S (q 11) K.bytes)
    (known : g (hashKey K) ≠ 0#64 → (g (hashKey K) + 112#64, 1) ∈ s.status)
    (link : (q 1).toNat % 2 = 0)
    (next : ∀ q' heap, q' 10 = haveWord W (g (hashKey K)) →
      HoldRun G V C S H f n s t l W c depth e q' heap → Spares f [(H.sp + 8#64, 16)] m heap →
      Frozen G.p m heap → Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64IndexHaveBase, q, m⟩ post := by
  obtain ⟨shown, last, bytes⟩ := run.known text
  have input := text.own
  rw [K.2] at input
  have object := run.site.object
  have top := run.top
  have free := run.index.free
  obtain ⟨state, readers, wait⟩ := run.index.lock
  simp only [BitVec.add_assoc, addLiterals] at readers wait
  obtain ⟨one, two, three, far⟩ := run.fixed args
  have apart := List.pairwise_cons.mp run.apart
  have second : Apart (H.i + 24#64, 24) (H.v, 32) := apart.1 _ (.tail _ (.head _))
  have sub : Covered [(q 2 + 8#64, 16), (q 10 + 40#64, 4)]
      [(H.sp + 8#64, 16), (H.i + 24#64, 24), (H.v, 4)] := by rw [top, arg]; region
  have still := run.now.world.still
  have more : Extends S (S.keep m ms) := extends_keep still
  have lasts : ∀ r ∈ ms, Lasting G m r := fun r mem =>
    (off r mem).lasting (run.now.held r (List.mem_append_right _ (kept r mem)))
  have wide {r : Word × Nat} (mem : r ∈ [(q 2 + 8#64, 16), (q 10 + 40#64, 4)]) :
      ∃ u ∈ holdRanges H.i H.v f, Part r u := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · obtain ⟨u, one, part⟩ := args _ (.head _)
      refine ⟨u, .tail _ (.tail _ (.tail _ one)), Part.trans ?_ part⟩
      rw [top]
      exact .refl
    · refine ⟨_, .head _, ?_⟩
      rw [arg]
      region
  have ready {ks : List (Word × Nat)} (part : ∀ r ∈ ks, r ∈ s.ranges) :=
    ((run.start (qs := []) (ks := ks) (rs := [(q 2 + 8#64, 16), (q 10 + 40#64, 4)])
      (d := G.deep + 48) (k := 0) link args (by rw [top, arg]; region) (fun _ mem => nomatch mem)
      part deep (Nat.zero_le _) (by rw [top, arg]; go_separate)).keep
        lasts fun r mem u at_ x hit other => by
          obtain ⟨w, inside, part⟩ := wide mem
          exact run.clear u (kept u at_) w inside x other (part x hit)).input (more.within input)
  have table : IndexAt G V (S.keep m ms) (q 10) g k := by
    rw [arg]
    refine ⟨object.toShown, more.within own, ms, ?_, fun r mem => keep_within mem⟩
    rw [more.read own]
    exact lib.nodes_same nodes fun r mem => run.quiet r (kept r mem)
  have key : keyAt m (q 11) 32 = hashKey K := hashKey_at bytes
  have call : Leads G.p G.lib ⟨btcdRV64IndexHaveBase, q, m⟩
      (Returned G ⟨btcdRV64IndexHaveBase, q, m⟩ [(q 2 + 8#64, 16), (q 10 + 40#64, 4)] 0
        fun q' heap => q' 10 = haveWord W (g (hashKey K)) ∧
          readLE heap (q 10 + 40#64) 4 = 0#64) := by
    by_cases none : g (hashKey K) = 0#64
    · refine (leads_haveNone look lib jumps code (ready (ks := []) fun _ mem => nomatch mem)
        (by rw [top]; region) (by rw [arg]; region) (by rw [arg]; exact readers) table shown
        (by rw [key]; exact none)).mono fun o back => back.imp fun q' heap out => ⟨?_, out.2⟩
      rw [out.1, none]
      rfl
    · have mem := known none
      refine (leads_haveNode look lib jumps code (ready (ks := [(g (hashKey K) + 112#64, 1)]) (by
        simpa using BestStore.rest_sub (BestStore.rest_status mem)))
        (by rw [top]; region) (by rw [arg]; region) (by rw [arg]; exact readers) table shown
        (by rw [key]) none (run.index.bytes _ mem).toShown).mono
          fun o back => back.imp fun q' heap out => ⟨?_, out.2⟩
      rw [out.1, run.index.status _ mem, haveWord, ite_eq_right none]
  refine run.call lib coins args (rs := [(q 2 + 8#64, 16), (q 10 + 40#64, 4)]) (k := 0) call sub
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

end BtcLean.Impl.ISA.RV64.Chain
