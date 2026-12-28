import BtcLean.Impl.ISA.BlockImages.BtcdCacheAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinMapRules
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # The maps of btcd's coin cache on x86-64

  The coin cache keeps its entries in a `mapSlice`, a list of maps from outpoints to pointers
  behind a lock. Its users do not look inside: they see one map. The relation between the memory
  and this map is a `CoinMapView`, as for a single map of the Go runtime.

  Each field of `MapSliceLibrary` is the theorem that a proof of the machine code of the method
  would give. The addresses are those of the linked binary. The bound `total` assumes that the
  random hash function spreads the keys.

  Checked claims:
  * `leads_slicePut`: a call of `put`.
  * `leads_sliceDelete`: a call of `delete`.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation CoinMapRules CoinMapView Fresh Given Now Pool
  keyAt)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.RV64.Go
  (Able Activation CoinMapRules CoinMapView Fresh Given Now Pool keyAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The methods of a `mapSlice`. The `mapSlice` at RAX is the map `W`, and the outpoint is on
the stack. The methods take at most `deep` bytes of stack. -/
structure MapSliceLibrary (G : Program) (W : CoinMapView) (deep : Nat) : Prop
    extends CoinMapRules W where
  /-- The methods call the runtime. -/
  runtime : G.deep ≤ deep
  /-- `get` returns the pointer of the outpoint in RAX, which is zero if the map does not have
  the outpoint. RBX says whether it does. `get` and `delete` store a register in the argument
  area of the caller, and no range of the map may have the return address. -/
  get : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (n : Nat),
    W.holds m (r 0) ms f n → (∀ s ∈ ms, Able G.base S s) → Linked G.p BtcdCacheAMD64.image m →
    Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48) → (∀ s ∈ ms, Away s [(r 4, 8)]) →
    Ready G S r m [(r 4 + 8#64, 48)] ms deep 0 →
    Leads G.p G.lib ⟨btcdAMD64CacheGetBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CacheGetBase, r, g, m, fs⟩ ([(r 4 + 8#64, 48)] ++ ms) 0
        fun q heap => W.holds heap (r 0) ms f n ∧
          q 0 = (f (keyAt m (r 4 + 8#64) 36)).getD 0#64 ∧
          q 3 = if (f (keyAt m (r 4 + 8#64) 36)).isSome then 1#64 else 0#64)
  /-- `put` sets the pointer of the outpoint to RBX. RCX has the memory that the entries take,
  which the method only needs to size a new map. The storage of the map may be new. -/
  put : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (n : Nat),
    W.holds m (r 0) ms f n → (∀ s ∈ ms, Able G.base S s) → Linked G.p BtcdCacheAMD64.image m →
    Ready G S r m [(r 4 + 8#64, 64)] ms deep (W.total n) →
    Leads G.p G.lib ⟨0x7c30e0#64, r, g, m, fs⟩
      (Returned G ⟨0x7c30e0#64, r, g, m, fs⟩ ([(r 4 + 8#64, 64)] ++ ms) (W.total n)
        fun _ heap => ∃ ms', (∀ s ∈ ms', Fresh G.base m heap ms s) ∧
          W.holds heap (r 0) ms'
            (Function.update f (keyAt m (r 4 + 8#64) 36) (some (r 3))) (n + 1))
  /-- `delete` removes the outpoint. The storage of the map may be new. -/
  delete : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (n : Nat),
    W.holds m (r 0) ms f n → (∀ s ∈ ms, Able G.base S s) → Linked G.p BtcdCacheAMD64.image m →
    Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48) → (∀ s ∈ ms, Away s [(r 4, 8)]) →
    Ready G S r m [(r 4 + 8#64, 48)] ms deep 0 →
    Leads G.p G.lib ⟨btcdAMD64CacheDeleteBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CacheDeleteBase, r, g, m, fs⟩ ([(r 4 + 8#64, 48)] ++ ms) 0
        fun _ heap => ∃ ms', (∀ s ∈ ms', Fresh G.base m heap ms s) ∧
          W.holds heap (r 0) ms' (Function.update f (keyAt m (r 4 + 8#64) 36) none) n)

variable {G : Program} {S : Given} {A : Activation} {W : CoinMapView} {sp : Word}
  {depth D k n : Nat} {w l new ms ks : List (Word × Nat)} {m m' : Memory} {r : Nat → Word}
  {post : State → Prop} {f : List (BitVec 8) → Option Word} {b : List (BitVec 8)}
  {g : Flags} {fs : Word}

/-- A call of `put`. The new ranges `ms'` of the map replace the ranges `ms`. -/
theorem leads_slicePut (lib : MapSliceLibrary G W D) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l ms m) (other : Pool G.base S A sp l ks m)
    (apart : ∀ s ∈ ms, Away s ks)
    (map : W.holds m' (r 0) ms f n) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 64)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : D ≤ depth) (sub : Covered [(sp + 8#64, 64)] w)
    (use : Covered [(sp + 8#64, 64)] l) (inner : Covered w l) (cheap : W.total n ≤ k)
    (key : keyAt m' (sp + 8#64) 36 = b) (code : Linked G.p BtcdCacheAMD64.image m')
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - W.total n) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 64)] m' heap →
      Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ ms',
        (Pool G.base S A sp l ms' heap ∧ (∀ s ∈ ms', Away s ks) ∧
          ∀ s ∈ ms', Fresh G.base A.mem heap ms s) ∧
        W.holds heap (r 0) ms' (Function.update f b (some (r 3))) (n + 1)) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c30e0#64, r, g, m', fs⟩ post := by
  subst top key
  have ready := ready_pool (G := G) now pool stores link high clear forward low_zero high_zero
    rfl thread sub use (qs := []) (fun _ mem => nomatch mem) deep cheap
    ⟨fun _ mem => (nomatch mem), trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 64)]) now pool other apart
    (lib.put S r g m' fs ms f n map pool.able code ready) stores rfl sub use inner cheap
    fun q g' heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, other, bytes, ms', fresh, out⟩ := out
  exact next q g' heap top same forward was after still spares
    ⟨other, bytes, ms', renew _ fresh, out⟩ frozen

/-- A call of `delete`. The new ranges `ms'` of the map replace the ranges `ms`. -/
theorem leads_sliceDelete (lib : MapSliceLibrary G W D) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l ms m) (other : Pool G.base S A sp l ks m)
    (apart : ∀ s ∈ ms, Away s ks)
    (map : W.holds m' (r 0) ms f n) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 48)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : D ≤ depth) (sub : Covered [(sp + 8#64, 48)] w)
    (use : Covered [(sp + 8#64, 48)] l) (inner : Covered w l)
    (key : keyAt m' (sp + 8#64) 36 = b) (code : Linked G.p BtcdCacheAMD64.image m')
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 48)) (slot : Covered [(sp, 8)] l)
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 48)] m' heap →
      Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ ms',
        (Pool G.base S A sp l ms' heap ∧ (∀ s ∈ ms', Away s ks) ∧
          ∀ s ∈ ms', Fresh G.base A.mem heap ms s) ∧
        W.holds heap (r 0) ms' (Function.update f b none) n) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64CacheDeleteBase, r, g, m', fs⟩ post := by
  subst top key
  have ready := ready_pool (G := G) now pool stores link high clear forward low_zero high_zero
    rfl thread sub use (qs := []) (fun _ mem => nomatch mem) deep (Nat.zero_le k)
    ⟨fun _ mem => (nomatch mem), trivial⟩
  have past : ∀ s ∈ ms, Away s [(r 4, 8)] := fun s mem =>
    List.forall_mem_singleton.mpr fun x hit other => by
      obtain ⟨u, one, part⟩ := slot _ (.head _)
      exact pool.away s mem u one x hit (part x other)
  refine leads_renew (rs := [(r 4 + 8#64, 48)]) now pool other apart
    (lib.delete S r g m' fs ms f n map pool.able code spill past ready) stores rfl sub use inner
    (Nat.zero_le k)
    fun q g' heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, other, bytes, ms', fresh, out⟩ := out
  exact next q g' heap top same forward was after still spares
    ⟨other, bytes, ms', renew _ fresh, out⟩ frozen

end BtcLean.Impl.ISA.X86.Go
