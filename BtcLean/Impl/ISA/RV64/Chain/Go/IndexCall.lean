import BtcLean.Impl.ISA.RV64.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # Changes of the block index during the run of a Go function

  The map of the nodes and the set of the new nodes are two pools. A change of
  one of them keeps the other.

  Checked claims:
  * `leads_assign`: the call of `mapassign` for the map of the nodes.
  * `leads_mark`: the call of `mapassign_fast64ptr` for the set of the new nodes.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {V : IndexView} {sp : Word} {depth k n : Nat}
  {w l new ms hs ks : List (Word × Nat)} {m m' : Memory} {r : Nat → Word} {post : State → Prop}
  {f : List (BitVec 8) → Word} {K : Finset Word} {b : List (BitVec 8)}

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
    Leads G.p G.lib ⟨0x1d610#64, r, m'⟩ post := by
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
    Leads G.p G.lib ⟨0x1ea78#64, r, m'⟩ post := by
  subst top
  have ready := now.ready_pool (qs := []) pool stores link rfl thread sub use
    (fun _ mem => by cases mem) deep cheap ⟨fun _ mem => (nomatch mem), trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 24)]) now pool other apart
    (lib.mark S r m' hs K type map ready pool.able) stores rfl thread sub use inner
    cheap fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, other, same, shown, hs', fresh, out⟩ := out
  exact next q heap top thread was after still spares
    ⟨other, same, shown, hs', renew _ fresh, out⟩ frozen

end BtcLean.Impl.ISA.RV64.Go
