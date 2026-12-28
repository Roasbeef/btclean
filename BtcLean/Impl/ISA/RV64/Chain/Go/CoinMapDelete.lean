import BtcLean.Impl.ISA.RV64.Chain.Go.CoinMap
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # Removing a key from a map of the Go runtime

  `mapdelete` changes only the storage of the map, and it takes nothing from the heap.

  Checked claims:
  * `leads_coinDelete`: a call of `mapdelete`. The new ranges of the map replace the old
    ones.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- `mapdelete` removes the key at X12 from the map at X11. -/
structure CoinMapDelete (G : Program) (V : CoinMapView) : Prop where
  /-- The storage of the map may be new. -/
  delete : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (f : List (BitVec 8) → Option Word) (n : Nat),
    r 10 = coinMapType → V.holds m (r 11) ms f n → (∀ s ∈ ms, Able G S s) →
    Ready G S r m [(r 2 + 8#64, 24)] ((r 12, 36) :: ms) G.deep 0 →
    Shown G.p.readable 1 (r 12, 36) →
    Leads G.p G.lib ⟨0x7a9f0#64, r, m⟩
      (Returned G ⟨0x7a9f0#64, r, m⟩ ([(r 2 + 8#64, 24)] ++ ms) 0 fun _ heap =>
        ∃ ms', (∀ s ∈ ms', Fresh G m heap ms s) ∧
          V.holds heap (r 11) ms' (Function.update f (keyAt m (r 12) 36) none) n)

variable {G : Program} {S : Given} {A : Activation} {V : CoinMapView} {sp : Word}
  {depth k n : Nat} {w l new ms ks : List (Word × Nat)} {m m' : Memory} {r : Nat → Word}
  {post : Btcd.RiscV.State → Prop} {f : List (BitVec 8) → Option Word} {b : List (BitVec 8)}

/-- A call of `mapdelete`. The new ranges `ms'` of the map replace the ranges `ms`. -/
theorem leads_coinDelete (lib : CoinMapDelete G V) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l ms m) (other : Pool G S A sp l ks m) (apart : ∀ s ∈ ms, Away s ks)
    (map : V.holds m' (r 11) ms f n) (type : r 10 = coinMapType) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 12, 36)] l)
    (shown : Shown G.p.readable 1 (r 12, 36)) (key : keyAt m' (r 12) 36 = b)
    (far : Away (sp + 8#64, 24) [(r 12, 36)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ ms',
        (Pool G S A sp l ms' heap ∧ (∀ s ∈ ms', Away s ks) ∧
          ∀ s ∈ ms', Fresh G A.mem heap ms s) ∧
        V.holds heap (r 11) ms' (Function.update f b none) n) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x7a9f0#64, r, m'⟩ post := by
  subst top key
  have ready := now.ready_pool pool stores link rfl thread sub use own deep
    (Nat.zero_le k) ⟨by simpa using far, trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 24)]) now pool other apart
    (lib.delete S r m' ms f n type map pool.able ready shown) stores rfl thread sub use inner
    (Nat.zero_le k) fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, other, same, ms', fresh, out⟩ := out
  exact next q heap top thread was after still spares ⟨other, same, ms', renew _ fresh, out⟩
    frozen

end BtcLean.Impl.ISA.RV64.Go
