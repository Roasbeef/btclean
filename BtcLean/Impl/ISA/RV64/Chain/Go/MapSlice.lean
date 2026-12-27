import BtcLean.Impl.ISA.BlockImages.BtcdCacheRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinMapRules
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall
import BtcLean.Impl.ISA.RV64.Chain.Go.Ready
import BtcLean.Impl.ISA.RV64.Chain.Go.Returned
import BtcLean.Impl.ISA.RV64.Chain.Go.SetView
import BtcLean.Impl.ISA.RV64.WideBlock

/-!
  # The maps of btcd's coin cache

  The coin cache keeps its entries in a `mapSlice`, a list of maps from outpoints to pointers
  behind a lock. Its users do not look inside: they see one map. The relation between the memory
  and this map is a `CoinMapView`, as for a single map of the Go runtime.

  Each field of `MapSliceLibrary` is the theorem that a proof of the machine code of the method
  would give. The addresses are those of the linked binary. The bound `total` assumes that the
  random hash function spreads the keys.

  Checked claims:
  * `leads_slicePut`: a call of `put`.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The methods of a `mapSlice`. The `mapSlice` at X10 is the map `W`, and the outpoint is on
the stack. The methods take at most `deep` bytes of stack. -/
structure MapSliceLibrary (G : Program) (W : CoinMapView) (deep : Nat) : Prop
    extends CoinMapRules W where
  /-- The methods call the runtime. -/
  runtime : G.deep ≤ deep
  /-- `get` returns the pointer of the outpoint in X10, which is zero if the map does not have
  the outpoint. X11 says whether it does. -/
  get : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (f : List (BitVec 8) → Option Word) (n : Nat),
    W.holds m (r 10) ms f n → (∀ s ∈ ms, Able G S s) → Linked G.p BtcdCacheRV64.image m →
    Linked G.p BtcdJumpsRV64.image m → Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48) →
    Ready G S r m [(r 2 + 8#64, 48)] ms deep 0 →
    Leads G.p G.lib ⟨btcdRV64CacheGetBase, r, m⟩
      (Returned G ⟨btcdRV64CacheGetBase, r, m⟩ ([(r 2 + 8#64, 48)] ++ ms) 0 fun q heap =>
        W.holds heap (r 10) ms f n ∧ q 10 = (f (keyAt m (r 2 + 8#64) 36)).getD 0#64 ∧
          q 11 = if (f (keyAt m (r 2 + 8#64) 36)).isSome then 1#64 else 0#64)
  /-- `put` sets the pointer of the outpoint to X11. X12 has the memory that the entries take,
  which the method only needs to size a new map. The storage of the map may be new. -/
  put : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (f : List (BitVec 8) → Option Word) (n : Nat),
    W.holds m (r 10) ms f n → (∀ s ∈ ms, Able G S s) → Linked G.p BtcdCacheRV64.image m →
    Ready G S r m [(r 2 + 8#64, 64)] ms deep (W.total n) →
    Leads G.p G.lib ⟨0x2ef468#64, r, m⟩
      (Returned G ⟨0x2ef468#64, r, m⟩ ([(r 2 + 8#64, 64)] ++ ms) (W.total n) fun _ heap =>
        ∃ ms', (∀ s ∈ ms', Fresh G m heap ms s) ∧
          W.holds heap (r 10) ms'
            (Function.update f (keyAt m (r 2 + 8#64) 36) (some (r 11))) (n + 1))
  /-- `delete` removes the outpoint. The storage of the map may be new. -/
  delete : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (f : List (BitVec 8) → Option Word) (n : Nat),
    W.holds m (r 10) ms f n → (∀ s ∈ ms, Able G S s) → Linked G.p BtcdCacheRV64.image m →
    Linked G.p BtcdJumpsRV64.image m → Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48) →
    Ready G S r m [(r 2 + 8#64, 48)] ms deep 0 →
    Leads G.p G.lib ⟨btcdRV64CacheDeleteBase, r, m⟩
      (Returned G ⟨btcdRV64CacheDeleteBase, r, m⟩ ([(r 2 + 8#64, 48)] ++ ms) 0 fun _ heap =>
        ∃ ms', (∀ s ∈ ms', Fresh G m heap ms s) ∧
          W.holds heap (r 10) ms' (Function.update f (keyAt m (r 2 + 8#64) 36) none) n)

variable {G : Program} {S : Given} {A : Activation} {W : CoinMapView} {sp : Word}
  {depth D k n : Nat} {w l new ms ks : List (Word × Nat)} {m m' : Memory} {r : Nat → Word}
  {post : Btcd.RiscV.State → Prop} {f : List (BitVec 8) → Option Word} {b : List (BitVec 8)}

/-- A call of `put`. The new ranges `ms'` of the map replace the ranges `ms`. -/
theorem leads_slicePut (lib : MapSliceLibrary G W D) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l ms m) (other : Pool G S A sp l ks m) (apart : ∀ s ∈ ms, Away s ks)
    (map : W.holds m' (r 10) ms f n) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : D ≤ depth) (sub : Covered [(sp + 8#64, 64)] w)
    (use : Covered [(sp + 8#64, 64)] l) (inner : Covered w l) (cheap : W.total n ≤ k)
    (key : keyAt m' (sp + 8#64) 36 = b) (code : Linked G.p BtcdCacheRV64.image m')
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - W.total n) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 64)] m' heap →
      Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ ms',
        (Pool G S A sp l ms' heap ∧ (∀ s ∈ ms', Away s ks) ∧
          ∀ s ∈ ms', Fresh G A.mem heap ms s) ∧
        W.holds heap (r 10) ms' (Function.update f b (some (r 11))) (n + 1)) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2ef468#64, r, m'⟩ post := by
  subst top key
  have ready := now.ready_pool pool stores link rfl thread sub use
    (qs := []) (fun _ mem => nomatch mem) deep cheap ⟨fun _ mem => (nomatch mem), trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 64)]) now pool other apart
    (lib.put S r m' ms f n map pool.able code ready) stores rfl thread sub use inner cheap
    fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, other, same, ms', fresh, out⟩ := out
  exact next q heap top thread was after still spares ⟨other, same, ms', renew _ fresh, out⟩
    frozen

/-- A call of `delete`. The new ranges `ms'` of the map replace the ranges `ms`. -/
theorem leads_sliceDelete (lib : MapSliceLibrary G W D) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l ms m) (other : Pool G S A sp l ks m) (apart : ∀ s ∈ ms, Away s ks)
    (map : W.holds m' (r 10) ms f n) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : D ≤ depth) (sub : Covered [(sp + 8#64, 48)] w)
    (use : Covered [(sp + 8#64, 48)] l) (inner : Covered w l)
    (key : keyAt m' (sp + 8#64) 36 = b) (code : Linked G.p BtcdCacheRV64.image m')
    (jumps : Linked G.p BtcdJumpsRV64.image m')
    (spill : Owned G.p.readable G.p.writable 8 (sp + 8#64, 48))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 48)] m' heap →
      Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ ms',
        (Pool G S A sp l ms' heap ∧ (∀ s ∈ ms', Away s ks) ∧
          ∀ s ∈ ms', Fresh G A.mem heap ms s) ∧
        W.holds heap (r 10) ms' (Function.update f b none) n) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64CacheDeleteBase, r, m'⟩ post := by
  subst top key
  have ready := now.ready_pool pool stores link rfl thread sub use
    (qs := []) (fun _ mem => nomatch mem) deep (Nat.zero_le k)
    ⟨fun _ mem => (nomatch mem), trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 48)]) now pool other apart
    (lib.delete S r m' ms f n map pool.able code jumps spill ready)
      stores rfl thread sub use inner (Nat.zero_le k)
    fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, other, same, ms', fresh, out⟩ := out
  exact next q heap top thread was after still spares ⟨other, same, ms', renew _ fresh, out⟩
    frozen

end BtcLean.Impl.ISA.RV64.Go
