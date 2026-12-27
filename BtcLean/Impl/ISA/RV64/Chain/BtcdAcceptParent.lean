import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.AcceptPhase
import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdIndexRead
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderSite
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeAt
import BtcLean.Impl.ISA.Symbolic.ByteStrings
import Std.Tactic.BVDecide

/-!
  # The parent of a new header in maybeAcceptBlockHeader of btcd on RV64

  Checked claims:
  * `leads_btcdFindNode`: `LookupNode` returns the node of a hash.
  * `leads_askParent`: the function returns an error if the parent of the
    header is unknown or invalid. Otherwise it goes on.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory} {i v w₁ w₂ : Word}
  {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {n cost : Nat} {H : Hash256}
  {h : BlockHeader} {out : (Nat → Word) → Memory → Prop}

private theorem low_half (x : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (x >>> 0)) = x &&& 0xffffffff#64 := by
  bv_decide

private theorem low_byte (x : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 0)) = x &&& 0xff#64 := by
  bv_decide

/-- `LookupNode` returns the node of a hash. -/
theorem leads_btcdFindNode (lib : IndexLibrary G V) (code : Linked G.p BtcdIndexRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] [(r 11, 32)] (G.deep + 48) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (lock : Owned G.p.readable G.p.writable 4 (r 10 + 40#64, 4))
    (free : readLE m (r 10 + 40#64) 4 = 0#64) (index : IndexAt G V S (r 10) f n)
    (key : Shown G.p.readable 1 (r 11, 32)) (bytes : Symbolic.Bytes m (r 11) H.bytes) :
    Leads G.p G.lib ⟨btcdRV64IndexLookupBase, r, m⟩
      (Returned G ⟨btcdRV64IndexLookupBase, r, m⟩ [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] 0
        fun q heap => q 10 = f (hashKey H) ∧ readLE heap (r 10 + 40#64) 4 = 0#64) := by
  rw [← hashKey_at bytes]
  exact leads_indexLookup lib code ready spill lock free index key

set_option maxRecDepth 65536 in
/-- The first stretch of the function looks up the parent. -/
theorem leads_askParent (rt : Runtime G) (lib : IndexLibrary G V) (types : BtcdTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p AcceptPart.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (site : HeaderSite G S (r 10) i v)
    (index : IndexAt G V S i f n) (tree : TreeAt G S f T) (head : HeaderAt G S (r 11) h)
    (ready : Ready G S r m (acceptWrites r i v) [] (G.deep + 808 + 248) cost)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24)) (cheap : 3 * G.fee ≤ cost)
    (free : readLE m (i + 40#64) 4 = 0#64) (free' : readLE m v 4 = 0#64)
    (word : readLE m (r 10 + 240#64) 8 = w₁) (word' : readLE m (r 10 + 248#64) 8 = w₂)
    (orphan : ∀ q heap, T h.prevBlockHash = [] → Refused G m (some 40) q heap → out q heap)
    (bad : ∀ q heap, T h.prevBlockHash ≠ [] → statusOf S f h.prevBlockHash &&& 12#64 ≠ 0#64 →
      Refused G m (some 41) q heap → out q heap) :
    Leads G.p G.lib ⟨btcdRV64AcceptHeaderBase, r, m⟩
      (AcceptPhase G S r m i v (f (hashKey h.prevBlockHash)) cost cost out 0x2d9ed2#64
        fun _ heap => AcceptFrame G r i v ∧ T h.prevBlockHash ≠ [] ∧
          statusOf S f h.prevBlockHash &&& 12#64 = 0#64 ∧
          readLE heap (r 10 + 240#64) 8 = w₁ ∧ readLE heap (r 10 + 248#64) 8 = w₂) := by
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  have headShown := head.shown
  have headOwn := head.own
  have before : Shown G.p.readable 1 (r 11 + 4#64, 32) := by
    simpa only [h.prevBlockHash.2] using head.previous.shown
  have before' : Within S.I (r 11 + 4#64, 32) := by
    simpa only [h.prevBlockHash.2] using head.previous.own
  delta acceptWrites at ready
  go_start 248
  go_run
  go_hold before'
  go_call leads_btcdFindNode (H := h.prevBlockHash) lib code with q heap ⟨node, free⟩
  · simp only [readMemory]
  · refine (head.previous.bytes still).same h.prevBlockHash.2 ?_
    region
  have site : AcceptFrame G r i v := ⟨link, thread, frame, spill, away, separate0, separate1,
    separate2⟩
  go_run
  have chain := tree.chain h.prevBlockHash
  by_cases none : T h.prevBlockHash = []
  · rw [ite_eq_left (chain.nil_iff.mpr none)]
    refine (leads_orphan (p := r 11 + 4#64) (m := m) rt jumps parts types ?_ site ?_ ?_ ?_ ?_ ?_ ?_
      before before').mono fun t back => .inl { back with
        out := ⟨back.out.1, back.out.2.1, back.out.2.2.1, orphan _ _ none back.out.2.2.2⟩ }
    · go_state
    all_goals first | with_reducible assumption | simp only [readMemory]
  rw [ite_eq_right (chain.nil_iff.not.mpr none)]
  obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil none
  rw [eq] at chain
  have known := chain.1.shown
  have own := tree.status _ none
  unfold statusOf at bad ⊢
  go_run
  go_call leads_indexStatus code with q' heap ⟨state, free⟩
  · simp only [readMemory]
  go_run
  refine leads_branch (fun fine => ?_) fun wrong => ?_
  · refine .done (.inr ⟨rfl, _, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_, ?_⟩, site, none,
      fine, ?_, ?_⟩)
    all_goals dsimp only
    · go_state
    all_goals first
      | with_reducible assumption
      | simp only [↓readPut, readMemory]
    · exact low_half _
    · exact low_byte _
  · refine (leads_badParent (p := r 11 + 4#64) (m := m) rt jumps parts types ?_ site ?_ ?_ ?_ ?_ ?_
      ?_ before before').mono fun t back => .inl { back with
        out := ⟨back.out.1, back.out.2.1, back.out.2.2.1, bad _ _ none wrong back.out.2.2.2⟩ }
    · go_state
    all_goals first | with_reducible assumption | simp only [↓readPut, readMemory]

end BtcLean.Impl.ISA.RV64.Chain
