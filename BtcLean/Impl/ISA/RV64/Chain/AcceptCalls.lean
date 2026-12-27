import BtcLean.Impl.ISA.RV64.Chain.BtcdIndexAdd
import BtcLean.Impl.ISA.RV64.Chain.BtcdIndexFlush

/-!
  # Calls that change the maps of btcd's block index

  The ranges of the maps form a pool of the caller. A call can replace them.

  Checked claims:
  * `leads_addNow`: `AddNode` in the middle of a run.
  * `leads_flushNow`: `flushToDB` in the middle of a run.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {V : IndexView} {sp i p g : Word}
  {depth e n : Nat} {w l new ms hs : List (Word × Nat)} {m m' : Memory} {r : Nat → Word}
  {post : State → Prop} {f : List (BitVec 8) → Word} {K : Finset Word} {k : List (BitVec 8)}

/-- `AddNode` adds a node to the map and to the set. -/
theorem leads_addNow (rt : Runtime G) (lib : IndexLibrary G V)
    (jumps : Linked G.p BtcdJumpsRV64.image m') (locks : Linked G.p BtcdLockRV64.image m')
    (code : Linked G.p BtcdIndexRV64.image m') (now : Now G S A sp depth w l new e m)
    (pool : Pool G S A sp l (ms ++ hs) m) (far : ∀ s ∈ ms, Away s hs) (object : r 10 = i)
    (nodes : V.nodes m' p ms f n) (marks : V.marks m' (readLE m' (i + 56#64) 8) hs K)
    (map : readLE m' (i + 48#64) 8 = p) (stores : Changes w m m') (link : (r 1).toNat % 2 = 0)
    (top : r 2 = sp) (thread : r 27 = G.thread) (deep : G.deep + 48 + 40 ≤ depth)
    (sub : Covered [(sp + 8#64, 16), (i + 24#64, 24)] w)
    (use : Covered [(sp + 8#64, 16), (i + 24#64, 24)] l) (inner : Covered w l)
    (own : Covered [(r 11 + 16#64, 32), (i + 48#64, 8), (i + 56#64, 8)] l)
    (cheap : V.total n + V.total K.card ≤ e)
    (separate : Separate [(sp + 8#64, 16), (i + 24#64, 24)]
      [(r 11 + 16#64, 32), (i + 48#64, 8), (i + 56#64, 8)])
    (spill : Owned G.p.readable G.p.writable 8 (sp + 8#64, 16))
    (obj : Shown G.p.readable 8 (i, 64))
    (lock : Owned G.p.readable G.p.writable 8 (i + 24#64, 24))
    (free : LockAt m' (i + 24#64) 0#64 0#64 0#64)
    (shown : Shown G.p.readable 1 (r 11, 48)) (key : keyAt m' (r 11 + 16#64) 32 = k)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new e m' →
      Now G S A sp depth w l new (e - (V.total n + V.total K.card)) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 16), (i + 24#64, 24)] m' heap →
      (LockAt heap (i + 24#64) 0#64 0#64 0#64 ∧ ∃ ms' hs',
        Pool G S A sp l (ms' ++ hs') heap ∧
        (∀ s ∈ ms' ++ hs', Fresh G A.mem heap (ms ++ hs) s) ∧
        V.nodes heap p ms' (Function.update f k (r 11)) (n + 1) ∧
        V.marks heap (readLE m' (i + 56#64) 8) hs' (insert (r 11) K) ∧
        (∀ s ∈ ms', Away s hs')) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64IndexAddBase, r, m'⟩ post := by
  subst top object
  have ready := now.ready_pool pool stores link rfl thread sub use own deep cheap separate
  have call := leads_indexAdd rt lib jumps locks code ready pool.able
    ((pool.less (qs := [(r 11 + 16#64, 32), (r 10 + 48#64, 8), (r 10 + 56#64, 8)]) own).away)
    spill obj lock free map rfl nodes marks shown key far
  refine leads_renew now pool .nil (fun _ _ _ mem => (nomatch mem)) call stores rfl thread sub use
    inner cheap fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, -, -, free, ms', hs', nodes, marks, apart, fresh, fresh'⟩ := out
  obtain ⟨pool, -, fresh⟩ := renew (ms' ++ hs') fun s mem => (List.mem_append.mp mem).elim
    (fun mem => (fresh s mem).more (List.subset_append_left ..))
    fun mem => (fresh' s mem).more (List.subset_append_right ..)
  exact next q heap top thread was after still spares
    ⟨free, ms', hs', pool, fresh, nodes, marks, apart⟩ frozen

/-- `flushToDB` saves the new nodes. The map stays the same. -/
theorem leads_flushNow (rt : Runtime G) (lib : IndexLibrary G V) (db : Database G V S i g)
    (type : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (jumps : Linked G.p BtcdJumpsRV64.image m') (locks : Linked G.p BtcdLockRV64.image m')
    (code : Linked G.p BtcdIndexRV64.image m') (now : Now G S A sp depth w l new e m)
    (pool : Pool G S A sp l (ms ++ hs) m) (far : ∀ s ∈ ms, Away s hs) (object : r 10 = i)
    (marks : V.marks m' (readLE m' (i + 56#64) 8) hs K) (nodes : Nodes G S K)
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0)
    (top : r 2 = sp) (thread : r 27 = G.thread) (deep : G.deep + 48 + 152 ≤ depth)
    (sub : Covered [(sp + 8#64, 8), (i + 24#64, 24), (i + 56#64, 8)] w)
    (use : Covered [(sp + 8#64, 8), (i + 24#64, 24), (i + 56#64, 8)] l) (inner : Covered w l)
    (cheap : 3 * G.fee ≤ e)
    (separate : Separate [(sp + 8#64, 8), (i + 24#64, 24), (i + 56#64, 8)] [])
    (spill : Owned G.p.readable G.p.writable 8 (sp + 8#64, 8))
    (lock : Owned G.p.readable G.p.writable 8 (i + 24#64, 24))
    (dirty : Owned G.p.readable G.p.writable 8 (i + 56#64, 8))
    (free : LockAt m' (i + 24#64) 0#64 0#64 0#64)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new e m' →
      Now G S A sp depth w l new (e - 3 * G.fee) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 8), (i + 24#64, 24), (i + 56#64, 8)] m' heap →
      (LockAt heap (i + 24#64) 0#64 0#64 0#64 ∧ (∀ s ∈ ms, Same s m heap) ∧ ∃ hs' K',
        Pool G S A sp l (ms ++ hs') heap ∧ (∀ s ∈ hs', Fresh G A.mem heap hs s) ∧
        V.marks heap (readLE heap (i + 56#64) 8) hs' K' ∧ (∀ s ∈ ms, Away s hs') ∧
        (q 10 = 0#64 ∧ K' = ∅ ∨ q 10 ≠ 0#64 ∧ K' = K ∧ V.fails ∧
          ∃ x ∈ K, readLE S.start (x + 112#64) 1 &&& 1#64 ≠ 0#64)) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64IndexFlushBase, r, m'⟩ post := by
  subst top object
  obtain ⟨maps, sets⟩ := pool.split
  have ready := now.ready_pool (qs := []) sets stores link rfl thread sub use
    (fun _ mem => (nomatch mem)) deep cheap separate
  have call := leads_indexFlush rt lib db type jumps locks code ready sets.able spill lock dirty
    free rfl marks nodes
  refine leads_renew now sets maps (fun s mem t one => (far t one s mem).symm) call stores rfl
    thread sub use inner cheap fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, maps, same, free, hs', K', marks, fresh, ends⟩ := out
  obtain ⟨sets, apart, fresh⟩ := renew hs' fresh
  exact next q heap top thread was after still spares ⟨free, same, hs', K', maps.join sets, fresh,
    marks, fun s mem t one => (apart t one s mem).symm, ends⟩ frozen

end BtcLean.Impl.ISA.RV64.Chain
