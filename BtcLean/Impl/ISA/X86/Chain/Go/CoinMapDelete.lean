import BtcLean.Impl.ISA.X86.Chain.Go.CoinMap
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # Removing a key from a map of the Go runtime on x86-64

  `mapdelete` changes only the storage of the map, and it takes nothing from the heap. The
  field of `CoinMapDelete` is the theorem that a proof of the machine code of the function
  would give. The address is that of the linked binary.

  Checked claims:
  * `leads_coinDelete`: a call of `mapdelete`. The new ranges of the map replace the old
    ones.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation CoinMapView Fresh Given Now Pool keyAt)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- `mapdelete` removes the key at RCX from the map at RBX. -/
structure CoinMapDelete (G : Program) (V : CoinMapView) : Prop where
  /-- The storage of the map may be new. -/
  delete : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (n : Nat),
    r 0 = coinMapType → V.holds m (r 3) ms f n → (∀ s ∈ ms, Able G.base S s) →
    Ready G S r m [(r 4 + 8#64, 24)] ((r 1, 36) :: ms) G.deep 0 →
    Shown (reads G.p) 1 (r 1, 36) →
    Leads G.p G.lib ⟨0x4869e0#64, r, g, m, fs⟩
      (Returned G ⟨0x4869e0#64, r, g, m, fs⟩ ([(r 4 + 8#64, 24)] ++ ms) 0 fun _ heap =>
        ∃ ms', (∀ s ∈ ms', Fresh G.base m heap ms s) ∧
          V.holds heap (r 3) ms' (Function.update f (keyAt m (r 1) 36) none) n)

variable {G : Program} {S : Given} {A : Activation} {V : CoinMapView} {sp : Word}
  {depth k n : Nat} {w l new ms ks : List (Word × Nat)} {m m' : Memory} {r : Nat → Word}
  {post : State → Prop} {f : List (BitVec 8) → Option Word} {b : List (BitVec 8)}
  {g : Flags} {fs : Word}

/-- A call of `mapdelete`. The new ranges `ms'` of the map replace the ranges `ms`. -/
theorem leads_coinDelete (lib : CoinMapDelete G V)
    (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l ms m)
    (other : Pool G.base S A sp l ks m) (apart : ∀ s ∈ ms, Away s ks)
    (map : V.holds m' (r 3) ms f n) (type : r 0 = coinMapType) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 1, 36)] l)
    (shown : Shown (reads G.p) 1 (r 1, 36)) (key : keyAt m' (r 1) 36 = b)
    (far : Away (sp + 8#64, 24) [(r 1, 36)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ ms',
        (Pool G.base S A sp l ms' heap ∧ (∀ s ∈ ms', Away s ks) ∧
          ∀ s ∈ ms', Fresh G.base A.mem heap ms s) ∧
        V.holds heap (r 3) ms' (Function.update f b none) n) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x4869e0#64, r, g, m', fs⟩ post := by
  subst top key
  have ready := ready_pool (G := G) now pool stores link high clear forward low_zero high_zero
    rfl thread sub use (qs := [(r 1, 36)]) own deep (Nat.zero_le k)
    ⟨by simpa using far, trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 24)]) now pool other apart
    (lib.delete S r g m' fs ms f n type map pool.able ready shown) stores rfl sub use inner
    (Nat.zero_le k)
    fun q g' heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, other, bytes, ms', fresh, out⟩ := out
  exact next q g' heap top same forward was after still spares
    ⟨other, bytes, ms', renew _ fresh, out⟩ frozen

end BtcLean.Impl.ISA.X86.Go
