import BtcLean.Impl.ISA.RV64.Chain.Coins.Through
import BtcLean.Impl.ISA.RV64.Chain.Connect.BestView

/-!
# The functions for the best block of a coin view

Checked claims: none, this module has definitions only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {V : CoinView p H}

/-- From the memory `m₀` on, `CCoinsViewCache::GetBestBlock` stores the hash at A0. The view is at
A1. The function may ask the view below, so it gets 64 KiB of stack. -/
def GetsBest (B : BestView V) (lib : Library) (m₀ : Memory) : Prop :=
  ∀ {r x coins F m}, Frozen p m₀ m → (r 1).toNat % 2 = 0 →
    Owned p.readable p.writable 16 (r 2 - 65536#64, 65536) →
    Owned p.readable p.writable 8 (r 10, 32) → Apart (r 2 - 65536#64, 65536) (r 10, 32) →
    (∀ q ∈ [(r 10, 32), (r 2 - 65536#64, 65536)], H.Owned m q.1 q.2 ∧ ∀ f ∈ F, Apart f q) →
    V.holds (r 11) coins F m → B.best (r 11) x F m → (∃ k, V.room (r 11) m (k + V.cost)) →
    Leads p lib ⟨coreRV64GetBestBlockBase, r, m⟩ (Handed H ⟨coreRV64GetBestBlockBase, r, m⟩
      (F ++ [(r 10, 32), (r 2 - 65536#64, 65536)]) fun q heap =>
        Through H (V.room (r 11)) F [(r 10, 32), (r 2 - 65536#64, 65536)] V.cost m heap ∧
          (∃ F', Spread H m F F' ∧ V.holds (r 11) coins F' heap) ∧ q 10 = r 10 ∧
            Spells (r 10) x.bytes heap)

/-- From the memory `m₀` on, `CCoinsViewCache::SetBestBlock` stores the hash at A1 in the view at
A0. -/
def SetsBest (B : BestView V) (lib : Library) (m₀ : Memory) : Prop :=
  ∀ {r x coins F m}, Frozen p m₀ m → (r 1).toNat % 2 = 0 →
    Owned p.readable p.writable 16 (r 2 - 4128#64, 4128) →
    H.Owned m (r 2 - 4128#64) 4128 → (∀ f ∈ F, Apart f (r 2 - 4128#64, 4128)) →
    Shown p.readable 1 (r 11, 32) → Apart (r 2 - 4128#64, 4128) (r 11, 32) →
    (∀ f ∈ F, Apart f (r 11, 32)) → Spells (r 11) x.bytes m → V.holds (r 10) coins F m →
    Leads p lib ⟨coreRV64SetBestBlockBase, r, m⟩ (Handed H ⟨coreRV64SetBestBlockBase, r, m⟩
      (F ++ [(r 2 - 4128#64, 4128)]) fun _ heap =>
        Through H (V.room (r 10)) F [(r 2 - 4128#64, 4128)] 0 m heap ∧
          V.holds (r 10) coins F heap ∧ B.best (r 10) x F heap)

end BtcLean.Impl.ISA.RV64.Chain
