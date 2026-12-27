import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderSite
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeAt
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdIndexRead
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.X86.Chain.Go.LowBits

/-!
  # The parent of a header in maybeAcceptBlockHeader of btcd on x86-64

  Checked claims:
  * `leads_btcdFindNode`: `LookupNode` returns the node of a hash in memory.
  * `leads_askParent`: the function looks up the parent. It returns an error if
    the index does not have the parent or if the parent is invalid. Otherwise it
    goes on.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Given HeaderSite IndexAt IndexView TreeAt hashKey hashKey_at statusOf)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {i v w₁ w₂ fs : Word} {g : Flags} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader}
  {n cost : Nat} {H : Hash256} {h : BlockHeader} {out : (Nat → Word) → Memory → Prop}

/-- `LookupNode` returns the node of a hash. -/
theorem leads_btcdFindNode (lib : IndexLibrary G V) (code : Linked G.p BtcdIndexAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0 + 40#64, 4)] [(r 3, 32)] (G.deep + 48) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (lock : Owned (reads G.p) (writes G.p) 4 (r 0 + 40#64, 4))
    (free : readLE m (r 0 + 40#64) 4 = 0#64) (index : IndexAt G.base V S (r 0) f n)
    (key : Shown (reads G.p) 1 (r 3, 32)) (bytes : Symbolic.Bytes m (r 3) H.bytes) :
    Leads G.p G.lib ⟨btcdAMD64IndexLookupBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64IndexLookupBase, r, g, m, fs⟩ [(r 4 + 8#64, 16), (r 0 + 40#64, 4)] 0
        fun q heap => q 0 = f (hashKey H) ∧ readLE heap (r 0 + 40#64) 4 = 0#64) := by
  rw [← hashKey_at bytes]
  exact leads_indexLookup lib code ready spill lock free index key

set_option maxRecDepth 65536 in
/-- The first stretch of the function looks up the parent. -/
theorem leads_askParent (rt : Runtime G) (lib : IndexLibrary G V) (types : BtcdTypes S)
    (parts : Linked G.p BtcdAcceptAMD64.image m)
    (code : Linked G.p BtcdIndexAMD64.image m) (site : HeaderSite G.base S (r 0) i v)
    (index : IndexAt G.base V S i f n) (tree : TreeAt G.base S f T) (head : HeaderAt G S (r 3) h)
    (ready : Ready G S r m (acceptWrites r i v) [] (G.deep + 816 + 256) cost)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24)) (cheap : 3 * G.fee ≤ cost)
    (free : readLE m (i + 40#64) 4 = 0#64) (free' : readLE m v 4 = 0#64)
    (word : readLE m (r 0 + 240#64) 8 = w₁) (word' : readLE m (r 0 + 248#64) 8 = w₂)
    (orphan : ∀ q heap, T h.prevBlockHash = [] → Refused G m (some 40) q heap → out q heap)
    (bad : ∀ q heap, T h.prevBlockHash ≠ [] → statusOf S f h.prevBlockHash &&& 12#64 ≠ 0#64 →
      Refused G m (some 41) q heap → out q heap) :
    Leads G.p G.lib ⟨btcdAMD64AcceptHeaderBase, r, g, m, fs⟩
      (AcceptPhase G S r g m fs i v (f (hashKey h.prevBlockHash)) cost cost out 0x7a1708#64
        fun _ heap => T h.prevBlockHash ≠ [] ∧ statusOf S f h.prevBlockHash &&& 12#64 = 0#64 ∧
          readLE heap (r 0 + 240#64) 8 = w₁ ∧ readLE heap (r 0 + 248#64) 8 = w₂) := by
  have ready₀ := ready
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object', _, _⟩ := site
  have siteShown : Shown (reads G.p) _ _ := siteShown
  have object : Owned (reads G.p) (writes G.p) _ _ := object
  have object' : Owned (reads G.p) (writes G.p) _ _ := object'
  have headShown := head.shown
  have headOwn := head.own
  have before : Shown (reads G.p) 1 (r 3 + 4#64, 32) := by
    simpa only [h.prevBlockHash.2] using head.previous.shown
  have before' : Within S.I (r 3 + 4#64, 32) := by
    simpa only [h.prevBlockHash.2] using head.previous.own
  delta acceptWrites at ready
  xgo_start 248
  xgo_run
  replace now := now.input before'
  xgo_call leads_btcdFindNode (H := h.prevBlockHash) lib code with q heap ⟨node, free⟩
  · refine (head.previous.bytes still).same h.prevBlockHash.2 ?_
    region
  xgo_run
  have chain := tree.chain h.prevBlockHash
  by_cases none : T h.prevBlockHash = []
  · rw [ite_eq_left (chain.nil_iff.mpr none)]
    refine (leads_orphan (p := r 3 + 4#64) (m := m) rt parts types ready₀ ?_ ?_ ?_ ?_ ?_
      before before').mono fun t back => .inl { back with
        out := ⟨back.out.1, back.out.2.1, back.out.2.2.1, orphan _ _ none back.out.2.2.2⟩ }
    · xgo_midway
    · go_state
    all_goals first | with_reducible assumption | simp only [readMemory]
  rw [ite_eq_right (chain.nil_iff.not.mpr none)]
  obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil none
  rw [eq] at chain
  have known : Shown (reads G.p) _ _ := chain.1.shown
  have own := tree.status _ none
  unfold statusOf at bad ⊢
  xgo_run
  xgo_call leads_indexStatus code with q' heap ⟨state, free⟩
  xgo_run
  refine leads_branch (fun fine => ?_) fun wrong => ?_
  · refine .done (.inr ⟨rfl, rfl, _, ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_, ?_⟩, none,
      (low_bits _ (by decide)).mp fine, ?_, ?_⟩)
    all_goals dsimp only
    · xgo_midway
    · go_state
    all_goals first
      | with_reducible assumption
      | simp only [readMemory]
    · exact half_slot _
    · exact byte_slot _
  · refine (leads_badParent (p := r 3 + 4#64) (m := m) rt parts types ready₀ ?_ ?_ ?_ ?_ ?_
      before before').mono fun t back => .inl { back with
        out := ⟨back.out.1, back.out.2.1, back.out.2.2.1,
          bad _ _ none ((low_bits _ (by decide)).not.mp wrong) back.out.2.2.2⟩ }
    · xgo_midway
    · go_state
    all_goals first | with_reducible assumption | simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
