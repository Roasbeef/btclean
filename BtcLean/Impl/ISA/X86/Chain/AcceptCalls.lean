import BtcLean.Impl.ISA.X86.Chain.BtcdIndexAdd
import BtcLean.Impl.ISA.X86.Chain.BtcdIndexFlush

/-!
  # Calls that change the maps of btcd's block index on x86-64

  The ranges of the maps form a pool of the caller. A call can replace them.

  Checked claims:
  * `leads_addNow`: `AddNode` in the middle of a run.
  * `leads_flushNow`: `flushToDB` in the middle of a run.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (LockAt)
open BtcLean.Impl.ISA.RV64.Go
  (Activation Constant Fresh Given IndexView Nodes Now Pool Separate keyAt)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {V : IndexView} {sp i p d fs : Word}
  {depth e n : Nat} {w l new ms hs : List (Word × Nat)} {m m' : Memory} {r : Nat → Word}
  {post : State → Prop} {f : List (BitVec 8) → Word} {K : Finset Word} {k : List (BitVec 8)}
  {g : Flags}

/-- `AddNode` adds a node to the map and to the set. -/
theorem leads_addNow (rt : Runtime G) (lib : IndexLibrary G V)
    (locks : Linked G.p BtcdLockAMD64.image m') (code : Linked G.p BtcdIndexAMD64.image m')
    (now : Now G.base S A sp depth w l new e m) (pool : Pool G.base S A sp l (ms ++ hs) m)
    (far : ∀ s ∈ ms, Away s hs) (object : r 0 = i)
    (nodes : V.nodes m' p ms f n) (marks : V.marks m' (readLE m' (i + 56#64) 8) hs K)
    (map : readLE m' (i + 48#64) 8 = p) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 16), (i + 24#64, 24)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64)
    (top : r 4 = sp) (thread : r 14 = G.thread) (deep : G.deep + 56 + 48 ≤ depth)
    (sub : Covered [(sp + 8#64, 16), (i + 24#64, 24)] w)
    (use : Covered [(sp + 8#64, 16), (i + 24#64, 24)] l) (inner : Covered w l)
    (own : Covered [(r 3 + 16#64, 32), (i + 48#64, 8), (i + 56#64, 8)] l)
    (own' : Covered [(sp, 8)] l)
    (cheap : V.total n + V.total K.card ≤ e)
    (separate : Separate [(sp + 8#64, 16), (i + 24#64, 24)]
      [(r 3 + 16#64, 32), (i + 48#64, 8), (i + 56#64, 8)])
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 16))
    (obj : Shown (reads G.p) 8 (i, 64))
    (lock : Owned (reads G.p) (writes G.p) 8 (i + 24#64, 24))
    (free : LockAt m' (i + 24#64) 0#64 0#64 0#64)
    (shown : Shown (reads G.p) 1 (r 3, 48)) (key : keyAt m' (r 3 + 16#64) 32 = k)
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new e m' →
      Now G.base S A sp depth w l new (e - (V.total n + V.total K.card)) heap →
      Still S.I S.start heap →
      Spares l [(sp + 8#64, 16), (i + 24#64, 24)] m' heap →
      (LockAt heap (i + 24#64) 0#64 0#64 0#64 ∧ ∃ ms' hs',
        Pool G.base S A sp l (ms' ++ hs') heap ∧
        (∀ s ∈ ms' ++ hs', Fresh G.base A.mem heap (ms ++ hs) s) ∧
        V.nodes heap p ms' (Function.update f k (r 3)) (n + 1) ∧
        V.marks heap (readLE m' (i + 56#64) 8) hs' (insert (r 3) K) ∧
        (∀ s ∈ ms', Away s hs')) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64IndexAddBase, r, g, m', fs⟩ post := by
  subst top object
  have ready := ready_pool now pool stores link high clear forward low_zero high_zero rfl thread
    sub use own deep cheap separate
  have wide : Covered [(r 4, 8), (r 3 + 16#64, 32), (r 0 + 48#64, 8), (r 0 + 56#64, 8)] l :=
    fun s mem => (List.mem_cons.mp mem).elim (fun eq => own' s (by simp [eq])) (own s)
  have call := leads_indexAdd (g := g) (fs := fs) rt lib locks code ready pool.able
    ((pool.less wide).away) spill obj lock free map rfl nodes marks shown key far
  refine leads_renew now pool .nil (fun _ _ _ mem => (nomatch mem)) call stores rfl sub use inner
    cheap fun q g' heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, -, -, free, ms', hs', nodes, marks, apart, fresh, fresh'⟩ := out
  obtain ⟨pool, -, fresh⟩ := renew (ms' ++ hs') fun s mem => (List.mem_append.mp mem).elim
    (fun mem => (fresh s mem).more (List.subset_append_left ..))
    fun mem => (fresh' s mem).more (List.subset_append_right ..)
  exact next q g' heap top same forward was after still spares
    ⟨free, ms', hs', pool, fresh, nodes, marks, apart⟩ frozen

/-- `flushToDB` saves the new nodes. The map stays the same. -/
theorem leads_flushNow (rt : Runtime G) (lib : IndexLibrary G V) (db : Database G V S i d)
    (type : Constant S btcdAMD64FlushClosureTypeBase btcdAMD64FlushClosureType)
    (locks : Linked G.p BtcdLockAMD64.image m') (code : Linked G.p BtcdIndexAMD64.image m')
    (now : Now G.base S A sp depth w l new e m) (pool : Pool G.base S A sp l (ms ++ hs) m)
    (far : ∀ s ∈ ms, Away s hs) (object : r 0 = i)
    (marks : V.marks m' (readLE m' (i + 56#64) 8) hs K) (nodes : Nodes G.base S K)
    (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 8), (i + 24#64, 24), (i + 56#64, 8)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64)
    (top : r 4 = sp) (thread : r 14 = G.thread) (deep : G.deep + 56 + 160 ≤ depth)
    (sub : Covered [(sp + 8#64, 8), (i + 24#64, 24), (i + 56#64, 8)] w)
    (use : Covered [(sp + 8#64, 8), (i + 24#64, 24), (i + 56#64, 8)] l) (inner : Covered w l)
    (own' : Covered [(sp, 8)] l) (cheap : 3 * G.fee ≤ e)
    (separate : Separate [(sp + 8#64, 8), (i + 24#64, 24), (i + 56#64, 8)] [])
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 8))
    (lock : Owned (reads G.p) (writes G.p) 8 (i + 24#64, 24))
    (dirty : Owned (reads G.p) (writes G.p) 8 (i + 56#64, 8))
    (free : LockAt m' (i + 24#64) 0#64 0#64 0#64)
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new e m' →
      Now G.base S A sp depth w l new (e - 3 * G.fee) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 8), (i + 24#64, 24), (i + 56#64, 8)] m' heap →
      (LockAt heap (i + 24#64) 0#64 0#64 0#64 ∧ (∀ s ∈ ms, Same s m heap) ∧ ∃ hs' K',
        Pool G.base S A sp l (ms ++ hs') heap ∧ (∀ s ∈ hs', Fresh G.base A.mem heap hs s) ∧
        V.marks heap (readLE heap (i + 56#64) 8) hs' K' ∧ (∀ s ∈ ms, Away s hs') ∧
        (q 0 = 0#64 ∧ K' = ∅ ∨ q 0 ≠ 0#64 ∧ K' = K ∧ V.fails ∧
          ∃ x ∈ K, readLE S.start (x + 112#64) 1 &&& 1#64 ≠ 0#64)) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64IndexFlushBase, r, g, m', fs⟩ post := by
  subst top object
  obtain ⟨maps, sets⟩ := pool.split
  have ready := ready_pool (qs := []) now sets stores link high clear forward low_zero high_zero
    rfl thread sub use (fun _ mem => (nomatch mem)) deep cheap separate
  have call := leads_indexFlush (g := g) (fs := fs) rt lib db type locks code ready sets.able
    ((sets.less own').away) spill lock dirty free rfl marks nodes
  refine leads_renew now sets maps (fun s mem t one => (far t one s mem).symm) call stores rfl
    sub use inner cheap fun q g' heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, maps, bytes, free, hs', K', marks, fresh, ends⟩ := out
  obtain ⟨sets, apart, fresh⟩ := renew hs' fresh
  exact next q g' heap top same forward was after still spares ⟨free, bytes, hs', K',
    maps.join sets, fresh, marks, fun s mem t one => (apart t one s mem).symm, ends⟩ frozen

end BtcLean.Impl.ISA.X86.Chain
