import BtcLean.Impl.ISA.BlockRules.CoinCache
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinsAt
import BtcLean.Impl.ISA.X86.Chain.Go.IndexAt
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # Looking for one outpoint in btcd's coin cache on x86-64

  btcd spends an input with a call of `fetchEntries` for a slice with one outpoint. The field of
  `FetchLibrary` is the theorem that a proof of the machine code would give for this call. It
  assumes that the database works.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able CoinMapView CoinsAt Fresh Given keyAt spendKey)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Wide

/-- `fetchEntries` for one outpoint. The database has the coins `base`. A call for a cache with
`n` entries takes at most `cost n` from the heap. -/
structure FetchLibrary (G : Program) (V : CoinMapView) (D : Nat) (base : OutPoint → Option Coin)
    (cost : Nat → Nat) : Prop where
  /-- More entries take more memory. -/
  mono : Monotone cost
  /-- The function returns a slice with the pointer that the map gives for the outpoint at RBX.
  It may load the entry from the database. Nobody changes the slice and the scripts of the new
  entry, which lie in the ranges `new`. -/
  fetch : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (ms es : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (t : CoinTable) (n : Nat)
      (o : OutPoint),
    Ready G S r m [(r 4 + 8#64, 32)] ((r 3, 36) :: (ms ++ es)) D (cost n) →
    (∀ s ∈ ms ++ es, Able G.base S s) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32) →
    CoinsAt G.base S V m (r 0 + 24#64) ms es f t n → keyAt m (r 3) 36 = spendKey o →
    r 1 = 1#64 →
    Leads G.p G.lib ⟨0x7c3aa0#64, r, g, m, fs⟩
      (Returned G ⟨0x7c3aa0#64, r, g, m, fs⟩ ([(r 4 + 8#64, 32)] ++ (ms ++ es)) (cost n)
        fun q heap => q 3 = 1#64 ∧ q 7 = 0#64 ∧ ∃ ms' es' f' t' new,
          (∀ s ∈ ms', Fresh G.base m heap ms s) ∧ (∀ s ∈ es', Fresh G.base m heap es s) ∧
          (∀ s ∈ new, Fresh G.base m heap [] s) ∧ (∀ s ∈ new, Away s (ms' ++ es')) ∧
          CoinsAt G.base (S.keep heap new) V heap (r 0 + 24#64) ms' es' f' t' (n + 1) ∧
          t.Fetched base o t' ∧ (q 0, 8) ∈ new ∧ Shown (reads G.p) 8 (q 0, 8) ∧
          readLE heap (q 0) 8 = (f' (spendKey o)).getD 0#64)

end BtcLean.Impl.ISA.X86.Go
