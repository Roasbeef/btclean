import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptGrow
import BtcLean.Impl.ISA.RV64.Chain.Go.Fewer
import BtcLean.Impl.ISA.RV64.Chain.HoldGrant

/-!
  # A new node for a header while a function works on the best chain

  Checked claims:
  * `HoldRun.init`: `initBlockNode` turns an object of the function into the last node of a
    chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t a x p : Word} {l r : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {h : BlockHeader}

/-- `initBlockNode` makes a node with the parent `p` from the header at `x`. -/
theorem HoldRun.init (run : HoldRun G V C S H ((a, 120) :: f) n s t l W c depth e q m)
    (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G) (hashes : HashLibrary G)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (work : Linked G.p BtcdWorkRV64.image m)
    (code : Linked G.p BtcdHeaderRV64.image m) (types : BtcdTypes S) (globals : BtcdGlobals G S)
    (args : Covered [(H.sp + 8#64, 24)] f) (apart : Apart (H.sp + 8#64, 24) (a, 120))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 8#64, 24))
    (obj : Owned G.p.readable G.p.writable 8 (a, 120)) (some : a ≠ 0#64)
    (deep : G.deep + 456 ≤ depth) (head : HeaderAt G S x h) (chain : ChainAt G S p r)
    (low : r.length + 1 < 2 ^ 31) (a₀ : q 10 = a) (a₁ : q 11 = x) (a₂ : q 12 = p)
    (link : (q 1).toNat % 2 = 0) (cheap : 10 * G.fee ≤ e)
    (next : ∀ w d cap q' heap, (ChainAt G (S.keep heap [(a, 112), (w, 32), (d, 8 * cap)]) a
          (h :: r) ∧ readLE heap a 8 = p ∧ Symbolic.Bytes heap (a + 16#64) h.hash.bytes ∧
          (∀ u ∈ H.kept, Same u m heap) ∧ ∀ u ∈ [(w, 32), (d, 8 * cap)],
            Fresh G H.entry.mem heap [] u ∧ Off G u ∧ Away u s.ranges ∧ Away u H.kept) →
      HoldRun G V C S (H.hosting [(w, 32), (d, 8 * cap)] heap) ((a, 120) :: f) n s t l W c depth
        (e - 10 * G.fee) q' heap →
      Spares ((a, 120) :: f) [(H.sp + 8#64, 24), (a, 120)] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64InitNodeBase, q, m⟩ post := by
  have top := run.top
  have sub : Covered [(H.sp + 8#64, 24), (a, 120)] ((a, 120) :: f) := by
    obtain ⟨u, mem, part⟩ := args _ (.head _)
    exact List.forall_mem_cons.mpr ⟨⟨u, .tail _ mem, part⟩,
      List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩⟩
  have ready := (run.toHoldState.ready (qs := []) (d := G.deep + 128 + 72 + 256)
    (k := 10 * G.fee) link sub (fun _ mem => nomatch mem) (by omega) cheap
    ⟨away_cons apart away_nil, away_nil, trivial⟩).smaller (l' := []) fun _ mem => nomatch mem
  subst a₀ a₁ a₂
  rw [← top] at ready spill
  have call := leads_initNew rt big math hashes jumps work code types globals ready spill obj head
    chain low some
  refine run.born (news := fun j : Word × Word × Nat => [(j.1, 32), (j.2.1, 8 * j.2.2)])
    (rs := [(H.sp + 8#64, 24), (q 10, 120)]) (k := 10 * G.fee)
    (out := fun j _ heap => ChainAt G (S.keep heap ((q 10, 112) :: [(j.1, 32),
      (j.2.1, 8 * j.2.2)])) (q 10) (h :: r) ∧ readLE heap (q 10) 8 = q 12 ∧
        Symbolic.Bytes heap (q 10 + 16#64) h.hash.bytes) lib coins (call.mono fun o back => ?_) sub
      cheap fun ⟨w, d, cap⟩ q' heap ⟨⟨one, two, three⟩, news⟩ run spares frozen =>
        next w d cap q' heap ⟨one, two, three, news⟩ run spares frozen
  rw [top] at back
  exact back.imp fun q' heap ⟨w, d, cap, one, two, rest⟩ => ⟨(w, d, cap),
    List.forall_mem_cons.mpr ⟨one, List.forall_mem_singleton.mpr two⟩, rest⟩

end BtcLean.Impl.ISA.RV64.Chain
