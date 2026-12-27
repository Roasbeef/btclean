import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptParent
import BtcLean.Impl.ISA.RV64.Chain.BtcdInitNode
import BtcLean.Impl.ISA.RV64.Chain.BtcdMedianTime
import BtcLean.Impl.ISA.RV64.Chain.Go.Frozen
import BtcLean.Impl.ISA.RV64.Chain.VoteCode
import BtcLean.Impl.ISA.RV64.Chain.VoteLibs
import BtcLean.Impl.ISA.RV64.Chain.VoteSite

/-!
  # The median time behind a header in btcd on RV64

  The method `PastMedianTime` of the block chain gets a header. It looks up the parent in
  the block index, makes a new node for the header and asks for the median time of the
  chain that ends with this node.

  Checked claims:
  * `leads_pastMedian`: the result is the median time past of the chain with the header.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {h : BlockHeader} {T : Hash256 → List BlockHeader} {i : Word} {f : List (BitVec 8) → Word}
  {n : Nat}

set_option maxRecDepth 65536 in
/-- `PastMedianTime` returns the median time of the last eleven blocks. The header at X11 is
the last one of them. -/
theorem leads_pastMedian (libs : VoteLibs G S V) (code : VoteCode G m)
    (site : VoteSite G S V T (r 10) i f n)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (i + 40#64, 4)] [] (G.deep + 128 + 72 + 256 + 192)
      (14 * G.fee + 176))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (free : readLE m (i + 40#64) 4 = 0#64) (head : HeaderAt G S (r 11) h)
    (known : T h.prevBlockHash ≠ []) (low : (T h.prevBlockHash).length + 1 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64PastMedianTimeBase, r, m⟩
      (Returned G ⟨btcdRV64PastMedianTimeBase, r, m⟩ [(r 2 + 8#64, 16), (i + 40#64, 4)]
        (14 * G.fee + 176) fun q heap => q 10 = 0#64 ∧
          q 11 = BitVec.ofNat 64 (medianTimePast (h :: T h.prevBlockHash) + epoch) ∧
          q 12 = localZone ∧ q 13 = 0#64 ∧ readLE heap (i + 40#64) 4 = 0#64) := by
  obtain ⟨jumps, votes, header, index, work, time⟩ := code
  have libs' := libs
  obtain ⟨rt, big, math, hashes, lib, sort, types, tables, globals, -⟩ := libs
  obtain ⟨shown, own, pointer, lock, off, nodes, tree⟩ := site
  have headShown := head.shown
  have headOwn := head.own
  have before : Text G S (r 11 + 4#64) h.prevBlockHash.bytes := head.previous
  have parent := tree.chain h.prevBlockHash
  have some : f (hashKey h.prevBlockHash) ≠ 0#64 := parent.nil_iff.not.mpr known
  have type : Within S.I (0x55d080#64, 48) := types.blockNode.own
  have size : readLE S.start 0x55d080#64 8 = 120#64 := types.blockNode.read 0 8 120 (by decide)
  go_start 192
  go_run 54
  go_copy heap
  have key : Symbolic.Bytes heap (r 2 + 18446744073709551504#64) h.prevBlockHash.bytes := by
    refine Bytes.copy ?_ h.prevBlockHash.2.le copy
    exact before.bytes (now.stores (by region)).world.still
  replace free := free_same (m' := heap) free (by region)
  clear copy
  go_run
  go_call leads_btcdFindNode (H := h.prevBlockHash) lib with q₁ heap ⟨found, unlocked⟩
  go_run
  rw [ite_eq_right some]
  go_run
  go_call rt.newObject _ _ _ 120 8 with q₂ heap ⟨fresh, obj, zeros⟩
  replace unlocked := free_same (m' := heap) unlocked (by region)
  clear zeros
  go_run
  go_call leads_initNew (h := h) (l := T h.prevBlockHash) rt big math hashes jumps work header
    types globals with q₃ heap ⟨w, d, cap, fresh', fresh'', chain, -⟩
  · exact fresh.ne_zero (by decide)
  replace unlocked := free_same (m' := heap) unlocked (by region)
  have last {s : Word × Nat} (mem : s ∈ [(d, 8 * cap), (w, 32), (q₂ 10, 120)]) : Lasting G heap s :=
    (now.made s mem).lasting now.first (List.forall_mem_nil _)
  refine leads_frozen [(q₂ 10, 112), (w, 32), (d, 8 * cap)]
    [(r 2 + 18446744073709551424#64, 192), (r 2 + 8#64, 16), (i + 40#64, 4)] (3 * G.fee + 176)
    now ?_ ?_ ?_ ?_ ?_ fun more now => ?_
  · simp only [List.forall_mem_cons]
    exact ⟨(last (s := (q₂ 10, 120)) (by simp)).part (by region), last (by simp), last (by simp),
      List.forall_mem_nil _⟩
  · region
  · region
  · simp only [List.forall_mem_cons]
    exact ⟨by region, by region, by region, List.forall_mem_nil _⟩
  · omega
  generalize S.keep heap [(q₂ 10, 112), (w, 32), (d, 8 * cap)] = S' at more now chain
  replace guard_in := more.within guard_in
  replace skirts := now.skirts
  replace still := now.world.still
  obtain ⟨-, -, -, -, -, -, types, tables, globals, -⟩ := libs'.more more
  go_run
  go_call leads_medianTime (h := h) (l := T h.prevBlockHash) rt sort jumps header types tables
    globals with q₄ heap ⟨nanos, seconds, zone⟩
  · exact ⟨chain, (ite_eq_right (List.cons_ne_nil _ _)).symm⟩
  replace unlocked := free_same (m' := heap) unlocked (by region)
  go_run
  go_return
  exact ⟨trivial, trivial, trivial, trivial, unlocked⟩

end BtcLean.Impl.ISA.RV64.Chain
