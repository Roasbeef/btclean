import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall
import BtcLean.Impl.ISA.RV64.Chain.Go.StateLibrary

/-!
  # The states of the deployments during the run of a Go function

  The caller owns the map of the states. Its ranges are a pool during the run.

  Checked claims:
  * `leads_recall`: the call of `mapaccess2` looks for the state of a block.
  * `leads_remember`: the call of `mapassign` returns the place for a new state.
  * `Now.put`: the function writes to the first range of a pool.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {W : StateView} {sp : Word} {depth k : Nat}
  {w l new ms : List (Word × Nat)} {m m' : Memory} {r : Nat → Word} {post : State → Prop}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {b : List (BitVec 8)}

/-- `mapaccess2` looks for the state of a block. The key is an input. -/
theorem leads_recall (lib : StateLibrary G W) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l ms m) (map : W.holds m' (r 11) ms c) (type : r 10 = statesType)
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Within S.I (r 12, 32))
    (shown : Shown G.p.readable 1 (r 12, 32)) (key : keyAt m' (r 12) 32 = b)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G S A sp l ms heap ∧ (∀ s ∈ ms, Same s m heap) ∧ W.holds heap (r 11) ms c ∧
        Shown G.p.readable 1 (q 10, 1) ∧ q 11 = (if (c.lookup b).isSome then 1#64 else 0#64) ∧
        (∀ s ∈ c.lookup b, readLE heap (q 10) 1 = BitVec.ofNat 64 s) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x1d648#64, r, m'⟩ post := by
  subst top key
  have skirts := now.skirts
  have now' := now.input own
  have pool' := pool.input own
  have ready := now'.ready_pool (qs := [(r 12, 32)]) pool' stores link rfl thread sub
    (fun s mem => by
      obtain ⟨q, one, part⟩ := use s mem
      exact ⟨q, .tail _ one, part⟩) (fun s mem => ⟨s, by
      rw [List.mem_singleton.mp mem]
      exact .head _, .refl⟩) deep (Nat.zero_le k) ⟨fun s mem => by
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨q, one, part⟩ := sub _ (.head _)
      exact fun x hit other => (now.able q one x (part x hit)).2.2 (own x other), trivial⟩
  refine leads_keep now pool (lib.find S r m' ms c type map ready shown) stores rfl thread sub use
    inner (Nat.zero_le k) fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨after', same, elem, found, value⟩ := out
  exact next q heap top thread was after still spares ⟨after', same, lib.same map
    fun s mem x hit => (same s mem x hit).trans (pool.same inner stores s mem x hit).symm, elem,
    found, value⟩ frozen

/-- `mapassign` returns the place for the state of a block. The place and the other ranges
`rest` of the map replace the ranges `ms`. The key is an input. -/
theorem leads_remember (lib : StateLibrary G W) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l ms m) (map : W.holds m' (r 11) ms c) (type : r 10 = statesType)
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Within S.I (r 12, 32))
    (cheap : W.total c.keys.card ≤ k) (shown : Shown G.p.readable 1 (r 12, 32))
    (key : keyAt m' (r 12) 32 = b)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - W.total c.keys.card) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      (∃ rest, (Pool G S A sp l ((q 10, 1) :: rest) heap ∧
          ∀ s ∈ (q 10, 1) :: rest, Fresh G A.mem heap ms s) ∧
        Away (q 10, 1) rest ∧ Owned G.p.readable G.p.writable 1 (q 10, 1) ∧
        ∀ (heap' : Memory) (s : Nat), (∀ s ∈ rest, Same s heap heap') →
          readLE heap' (q 10) 1 = BitVec.ofNat 64 s → s < 256 →
          W.holds heap' (r 11) ((q 10, 1) :: rest) (c.insert b s)) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x1d8c8#64, r, m'⟩ post := by
  subst top key
  have now' := now.input own
  have pool' := pool.input own
  have ready := now'.ready_pool (qs := [(r 12, 32)]) pool' stores link rfl thread sub
    (fun s mem => by
      obtain ⟨q, one, part⟩ := use s mem
      exact ⟨q, .tail _ one, part⟩) (fun s mem => ⟨s, by
      rw [List.mem_singleton.mp mem]
      exact .head _, .refl⟩) deep cheap ⟨fun s mem => by
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨q, one, part⟩ := sub _ (.head _)
      exact fun x hit other => (now.able q one x (part x hit)).2.2 (own x other), trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 24)]) now pool (ks := []) .nil
    (fun _ _ _ mem => (nomatch mem))
    (lib.assign S r m' ms c type map ready pool.able (pool.away_input own) shown) stores rfl thread
    sub use inner cheap fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, -, -, rest, fresh, out⟩ := out
  obtain ⟨after', -, fresh'⟩ := renew _ fresh
  exact next q heap top thread was after still spares ⟨rest, ⟨after', fresh'⟩, out⟩ frozen

/-- The function writes to the first range of a pool. All other ranges stay the same. -/
theorem Now.put {s : Word × Nat} (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l (s :: ms) m) (apart : Away s ms) (stores : Changes [s] m m') :
    Now G S A sp depth w l new k m' ∧ Pool G S A sp l (s :: ms) m' ∧ (∀ t ∈ ms, Same t m m') ∧
      ∀ t ∈ l, Same t m m' := by
  have able : ∀ t ∈ [s], Able G S t := fun t mem =>
    pool.able t (List.mem_singleton.mp mem ▸ .head _)
  refine ⟨((now.with_pool pool).stores (stores.mono fun t mem => ?_)).drop_pool,
    pool.stores able stores, fun t mem => ?_, fun t mem => ?_⟩
  · exact List.mem_append_right _ (List.mem_singleton.mp mem ▸ .head _)
  · exact same_changes same_refl stores fun u one x hit other => by
      rw [List.mem_singleton.mp one] at other
      exact apart t mem x other hit
  · exact same_changes same_refl stores fun u one x hit other => by
      rw [List.mem_singleton.mp one] at other
      exact pool.away s (.head _) t mem x other hit

end BtcLean.Impl.ISA.RV64.Go
