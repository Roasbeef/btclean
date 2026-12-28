import BtcLean.Impl.ISA.BlockRules.CoinCache
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Go.Ready
import BtcLean.Impl.ISA.RV64.Chain.Go.Returned

/-!
  # Looking for one outpoint in btcd's coin cache

  btcd spends an input with a call of `fetchEntries` for a slice with one outpoint. The field of
  `FetchLibrary` is the theorem that a proof of the machine code would give for this call. It
  assumes that the database works.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Wide

/-- `fetchEntries` for one outpoint. The database has the coins `base`. A call for a cache with
`n` entries takes at most `cost n` from the heap. -/
structure FetchLibrary (G : Program) (V : CoinMapView) (D : Nat) (base : OutPoint → Option Coin)
    (cost : Nat → Nat) : Prop where
  /-- More entries take more memory. -/
  mono : Monotone cost
  /-- The function returns a slice with the pointer that the map gives for the outpoint at X11.
  It may load the entry from the database. Nobody changes the slice and the scripts of the new
  entry, which lie in the ranges `new`. -/
  fetch : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms es : List (Word × Nat))
      (f : List (BitVec 8) → Option Word) (t : CoinTable) (n : Nat) (o : OutPoint),
    Ready G S r m [(r 2 + 8#64, 32)] ((r 11, 36) :: (ms ++ es)) D (cost n) →
    (∀ s ∈ ms ++ es, Able G S s) → Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32) →
    CoinsAt G S V m (r 10 + 24#64) ms es f t n → keyAt m (r 11) 36 = spendKey o →
    r 12 = 1#64 →
    Leads G.p G.lib ⟨0x2f4c78#64, r, m⟩
      (Returned G ⟨0x2f4c78#64, r, m⟩ ([(r 2 + 8#64, 32)] ++ (ms ++ es)) (cost n)
        fun q heap => q 11 = 1#64 ∧ q 13 = 0#64 ∧ ∃ ms' es' f' t' new,
          (∀ s ∈ ms', Fresh G m heap ms s) ∧ (∀ s ∈ es', Fresh G m heap es s) ∧
          (∀ s ∈ new, Fresh G m heap [] s) ∧ (∀ s ∈ new, Away s (ms' ++ es')) ∧
          CoinsAt G (S.keep heap new) V heap (r 10 + 24#64) ms' es' f' t' (n + 1) ∧
          t.Fetched base o t' ∧ (q 10, 8) ∈ new ∧ Shown G.p.readable 8 (q 10, 8) ∧
          readLE heap (q 10) 8 = (f' (spendKey o)).getD 0#64)

end BtcLean.Impl.ISA.RV64.Go
