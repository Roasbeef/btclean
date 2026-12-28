import BtcLean.Impl.ISA.RV64.Chain.Go.TreeAt
import BtcLean.Impl.ISA.RV64.Chain.VoteSite
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptGrow
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptParent
import BtcLean.Impl.ISA.X86.Chain.BtcdMedianTime
import BtcLean.Impl.ISA.X86.Chain.Go.Freeze
import BtcLean.Impl.ISA.X86.Chain.Go.HashWords
import BtcLean.Impl.ISA.X86.Chain.VoteCode
import BtcLean.Impl.ISA.X86.Chain.VoteLibs

/-!
  # The median time past for a soft fork in btcd on x86-64

  A soft fork starts at a median time. btcd asks for the median time of a block that it only
  has as a header. It looks up the parent, makes a node for the header and reads the times of
  the last blocks.

  Checked claims:
  * `leads_pastMedian`: the answer is the median time past of the chain with this header.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (ChainAt Given IndexView TreeAt Text epoch hashKey Lasting extends_keep extends_more
    live_same)
open BtcLean.Impl.ISA.RV64.Chain (VoteSite free_same)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {h : BlockHeader} {T : Hash256 → List BlockHeader} {i : Word} {f : List (BitVec 8) → Word}
  {n : Nat} {g : Flags} {fs : Word} {K : List (Word × Nat)} {l : List BlockHeader}

/-- `CalcPastMedianTime` for a node that the run has just made. -/
theorem leads_medianKept (libs : VoteLibs G S V) (code : Linked G.p BtcdHeaderAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16)] [] (G.deep + 72) (3 * G.fee + 176))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (last : ∀ s ∈ K, Lasting G.base m s) (away : Away (r 4 + 8#64, 16) K)
    (chain : CtxAt G (S.keep m K) (r 0) (r 3) (h :: l)) :
    Leads G.p G.lib ⟨btcdAMD64MedianTimeBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64MedianTimeBase, r, g, m, fs⟩ [(r 4 + 8#64, 16)] (3 * G.fee + 176)
        fun q _ => q 0 = 0#64 ∧
          q 3 = BitVec.ofNat 64 (medianTimePast (h :: l) + epoch) ∧ q 1 = localZone) :=
  have more := libs.more (extends_keep ready.world.still)
  leads_medianTime libs.rt libs.sort code more.types more.tables more.globals
    (ready.keep last (List.forall_mem_singleton.mpr away)) spill chain

set_option maxRecDepth 65536 in
/-- `PastMedianTime` returns the median time of the last eleven blocks. The header at RBX is
the last one of them. -/
theorem leads_pastMedian (libs : VoteLibs G S V) (code : VoteCode G m)
    (site : VoteSite G.base S V T (r 0) i f n)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (i + 40#64, 4)] [] (G.deep + 128 + 80 + 256 + 200)
      (14 * G.fee + 176))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (free : readLE m (i + 40#64) 4 = 0#64) (head : HeaderAt G S (r 3) h)
    (known : T h.prevBlockHash ≠ []) (low : (T h.prevBlockHash).length + 1 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64PastMedianTimeBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64PastMedianTimeBase, r, g, m, fs⟩ [(r 4 + 8#64, 16), (i + 40#64, 4)]
        (14 * G.fee + 176) fun q heap => q 0 = 0#64 ∧
          q 3 = BitVec.ofNat 64 (medianTimePast (h :: T h.prevBlockHash) + epoch) ∧
          q 1 = localZone ∧ q 7 = 0#64 ∧ readLE heap (i + 40#64) 4 = 0#64) := by
  obtain ⟨votes, header, index, work, time⟩ := code
  have libs' := libs
  obtain ⟨rt, -, big, math, hashes, lib, sort, types, tables, globals, -⟩ := libs
  obtain ⟨shown, own, pointer, lock, off, nodes, tree⟩ := site
  replace shown : Shown (reads G.p) 8 (r 0 + 160#64, 8) := shown
  replace lock : Owned (reads G.p) (writes G.p) 4 (i + 40#64, 4) := lock
  have headShown : Shown (reads G.p) 8 (r 3, 104) := head.shown
  have headOwn := head.own
  have before : Text G.base S (r 3 + 4#64) h.prevBlockHash.bytes := head.previous
  have parent := tree.chain h.prevBlockHash
  have some : f (hashKey h.prevBlockHash) ≠ 0#64 := parent.nil_iff.not.mpr known
  have type : Within S.I (0xa845e0#64, 48) := types.blockNode.own
  have size : readLE S.start 0xa845e0#64 8 = 120#64 := types.blockNode.read 0 8 120 (by decide)
  xgo_start 192
  xgo_run
  xgo_call leads_btcdFindNode (H := h.prevBlockHash) lib with q₁ heap ⟨found, unlocked⟩
  case call.bytes =>
    xgo_hash (before.bytes (fun _ _ => rfl)) with h.prevBlockHash.2
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 120 8 with q₂ heap ⟨fresh, obj, zeros⟩
  clear zeros
  xgo_run
  xgo_call leads_initNew (h := h) (l := T h.prevBlockHash) rt big math hashes work header types
    globals with q₃ heap ⟨w, d, cap, fresh', fresh'', chain, link', hash'⟩
  · exact fresh.ne_zero (by decide)
  replace unlocked := free_same (m' := heap) unlocked (by region)
  have last {s : Word × Nat} (mem : s ∈ [(d, 8 * cap), (w, 32), (q₂ 0, 120)]) :
      Lasting G.base heap s := (now.made s mem).lasting now.first (List.forall_mem_nil _)
  have last {s : Word × Nat} (mem : s ∈ [(d, 8 * cap), (w, 32), (q₂ 0, 120)]) :
      Lasting G.base heap s := (now.made s mem).lasting now.first (List.forall_mem_nil _)
  have kept : ∀ s ∈ [(q₂ 0, 112), (w, 32), (d, 8 * cap)], Lasting G.base heap s := by
    simp only [List.forall_mem_cons]
    exact ⟨(last (s := (q₂ 0, 120)) (by simp)).part (by region), last (by simp), last (by simp),
      List.forall_mem_nil _⟩
  xgo_run
  xgo_call leads_medianKept (h := h) (l := T h.prevBlockHash)
    (K := [(q₂ 0, 112), (w, 32), (d, 8 * cap)]) libs' header with q₄ heap ⟨nanos, seconds, zone⟩
  case call.last =>
    exact fun s mem => (kept s mem).grown fun x live => by
      rw [live_same (m := heap) now.able (by region)]
      exact live
  case call.chain =>
    refine ⟨(extends_more still (now.stores (by region)).world.still
      (fun s mem => ⟨s, mem, fun _ hit => hit⟩)
      ?_).chain chain, (ite_eq_right (List.cons_ne_nil _ _)).symm⟩
    simp only [List.forall_mem_cons]
    exact ⟨by region, by region, by region, List.forall_mem_nil _⟩
  replace unlocked := free_same (m' := heap) unlocked (by region)
  xgo_run
  xgo_return
  exact ⟨trivial, trivial, trivial, trivial, unlocked⟩

end BtcLean.Impl.ISA.X86.Chain
