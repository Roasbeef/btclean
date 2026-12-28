import BtcLean.Impl.ISA.RV64.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # Changes of the block index during the run of a Go function

  The map of the nodes and the set of the new nodes are two pools. A change of
  one of them keeps the other.

  Checked claims:
  * `leads_assign`: the call of `mapassign` for the map of the nodes.
  * `leads_mark`: the call of `mapassign_fast64ptr` for the set of the new nodes.
  * `leads_small`: the call of `makemap_small` for a new set.
  * `leads_start` and `leads_next`: the calls of `mapIterStart` and `mapIterNext`
    for this set.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {V : IndexView} {sp : Word} {depth k n : Nat}
  {w l new ms hs ks : List (Word × Nat)} {m m' : Memory} {r : Nat → Word} {post : State → Prop}
  {f : List (BitVec 8) → Word} {K : Finset Word} {b : List (BitVec 8)} {x : Word}
  {todo : List Word}

/-- `mapassign` returns the place for the value of a key. The place and the other
ranges `rest` of the map replace the ranges `ms`. -/
theorem leads_assign (lib : IndexLibrary G V) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l ms m) (other : Pool G S A sp l ks m) (apart : ∀ s ∈ ms, Away s ks)
    (map : V.nodes m' (r 11) ms f n) (type : r 10 = nodesType) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 12, 32)] l)
    (cheap : V.total n ≤ k) (shown : Shown G.p.readable 1 (r 12, 32)) (key : keyAt m' (r 12) 32 = b)
    (far : Away (sp + 8#64, 24) [(r 12, 32)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - V.total n) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ rest,
        (Pool G S A sp l ((q 10, 8) :: rest) heap ∧ (∀ s ∈ (q 10, 8) :: rest, Away s ks) ∧
          ∀ s ∈ (q 10, 8) :: rest, Fresh G A.mem heap ms s) ∧
        Away (q 10, 8) rest ∧ Owned G.p.readable G.p.writable 8 (q 10, 8) ∧
        ∀ (heap' : Memory) (v : Word), (∀ s ∈ rest, Same s heap heap') →
          readLE heap' (q 10) 8 = v →
          V.nodes heap' (r 11) ((q 10, 8) :: rest)
            (Function.update f b v) (n + 1)) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x1d8c8#64, r, m'⟩ post := by
  subst top key
  have ready := now.ready_pool pool stores link rfl thread sub use own deep cheap ⟨by
    simpa using far, trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 24)]) now pool other apart
    (lib.assign S r m' ms f n type map ready (pool.able) ?_ shown) stores rfl thread sub use inner
    cheap fun q heap top thread was after still spares out frozen => ?_
  · intro s mem
    obtain ⟨u, one, part⟩ := own _ (.head _)
    exact fun x hit other => pool.away s mem u one x other (part x hit)
  · obtain ⟨renew, other, same, rest, fresh, out⟩ := out
    exact next q heap top thread was after still spares ⟨other, same, rest, renew _ fresh, out⟩
      frozen

/-- `mapassign_fast64ptr` adds a node to the set. The ranges `hs'` of the set
replace the ranges `hs`. -/
theorem leads_mark (lib : IndexLibrary G V) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l hs m) (other : Pool G S A sp l ks m) (apart : ∀ s ∈ hs, Away s ks)
    (map : V.marks m' (r 11) hs K) (type : r 10 = marksType) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (cheap : V.total K.card ≤ k)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - V.total K.card) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ Shown G.p.readable 1 (q 10, 1) ∧
        (∃ hs', (Pool G S A sp l hs' heap ∧ (∀ s ∈ hs', Away s ks) ∧
          ∀ s ∈ hs', Fresh G A.mem heap hs s) ∧ V.marks heap (r 11) hs' (insert (r 12) K)) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x1ed30#64, r, m'⟩ post := by
  subst top
  have ready := now.ready_pool (qs := []) pool stores link rfl thread sub use
    (fun _ mem => by cases mem) deep cheap ⟨fun _ mem => (nomatch mem), trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 24)]) now pool other apart
    (lib.mark S r m' hs K type map ready pool.able) stores rfl thread sub use inner
    cheap fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, other, same, shown, hs', fresh, out⟩ := out
  exact next q heap top thread was after still spares
    ⟨other, same, shown, hs', renew _ fresh, out⟩ frozen

/-- `makemap_small` returns an empty set. Its ranges are a new pool. -/
theorem leads_small (lib : IndexLibrary G V) (now : Now G S A sp depth w l new k m)
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : G.deep ≤ depth) (inner : Covered w l) (cheap : G.fee ≤ k)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - G.fee) heap → Still S.I S.start heap →
      Spares l [] m' heap →
      (∃ hs, Pool G S A sp l hs heap ∧ (∀ s ∈ hs, Fresh G A.mem heap [] s) ∧
        V.marks heap (q 10) hs ∅) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x7a970#64, r, m'⟩ post := by
  have none {v : List (Word × Nat)} : Covered [] v := fun _ mem => (nomatch mem)
  refine leads_renew (rs := []) (hs := []) (ks := []) now .nil .nil (fun _ mem => (nomatch mem))
    (lib.small S r m' (now.ready stores link top thread none none none deep cheap trivial)) stores
    top thread none none inner cheap fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, -, -, hs, fresh, marks⟩ := out
  obtain ⟨pool, -, fresh⟩ := renew hs fresh
  exact next q heap top thread was after still spares ⟨hs, pool, fresh, marks⟩ frozen

/-- `mapIterStart` begins a loop over the set. -/
theorem leads_start (lib : IndexLibrary G V) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l hs m) (map : V.marks m' (r 11) hs K) (type : r 10 = marksType)
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : G.deep ≤ depth)
    (sub : Covered [(sp + 8#64, 24), (r 12, 96)] w) (use : Covered [(sp + 8#64, 24), (r 12, 96)] l)
    (inner : Covered w l) (iter : Owned G.p.readable G.p.writable 8 (r 12, 96))
    (zeros : Zeros m' (r 12) 96) (far : Away (sp + 8#64, 24) [(r 12, 96)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24), (r 12, 96)] m' heap →
      Pool G S A sp l hs heap ∧ (∀ s ∈ hs, Same s m heap) ∧
        (∃ todo, (∀ x ∈ todo, x ∈ K) ∧ V.visits heap (r 12) hs todo) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2a4c8#64, r, m'⟩ post := by
  subst top
  have ready := now.ready_pool (qs := []) pool stores link rfl thread sub use
    (fun _ mem => (nomatch mem)) deep (Nat.zero_le k)
    ⟨by simpa using far, fun _ mem => (nomatch mem), trivial⟩
  exact leads_keep now pool (lib.start S r m' hs K type map ready iter zeros) stores rfl thread
    sub use inner (Nat.zero_le k) next

/-- `mapIterNext` goes on to the next node. -/
theorem leads_next (lib : IndexLibrary G V) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l hs m) (visits : V.visits m' (r 10) hs (x :: todo))
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : G.deep ≤ depth)
    (sub : Covered [(sp + 8#64, 8), (r 10, 96)] w) (use : Covered [(sp + 8#64, 8), (r 10, 96)] l)
    (inner : Covered w l) (iter : Owned G.p.readable G.p.writable 8 (r 10, 96))
    (far : Away (sp + 8#64, 8) [(r 10, 96)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 8), (r 10, 96)] m' heap →
      Pool G S A sp l hs heap ∧ (∀ s ∈ hs, Same s m heap) ∧ V.visits heap (r 10) hs todo →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2a510#64, r, m'⟩ post := by
  subst top
  have ready := now.ready_pool (qs := []) pool stores link rfl thread sub use
    (fun _ mem => (nomatch mem)) deep (Nat.zero_le k)
    ⟨by simpa using far, fun _ mem => (nomatch mem), trivial⟩
  exact leads_keep now pool (lib.next S r m' hs x todo visits ready iter) stores rfl thread
    sub use inner (Nat.zero_le k) next

end BtcLean.Impl.ISA.RV64.Go
