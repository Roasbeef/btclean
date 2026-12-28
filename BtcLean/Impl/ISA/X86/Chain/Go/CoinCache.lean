import BtcLean.Impl.ISA.BlockRules.CoinLoad
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinCache
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinsAt
import BtcLean.Impl.ISA.X86.Chain.Go.Freeze
import BtcLean.Impl.ISA.X86.Chain.Go.IndexAt
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # The coin cache of btcd on x86-64

  The relation between the memory and the coins is that of the RV64 files. Each field of
  `CacheLibrary` is the theorem that a proof of the machine code of the function would give. The
  addresses are those of the linked binary. The fields assume that the database works.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able CacheView EntriesAt Extends Fresh Given OutPointsAt)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Wide

/-- The functions of the cache. -/
structure CacheLibrary (G : Program) (C : CacheView) : Prop where
  /-- More entries take more memory. -/
  mono : Monotone C.cost
  /-- The functions call the runtime. -/
  deep : G.deep ≤ C.deep
  /-- Only the ranges matter. -/
  same : ∀ {S m m' c cs U n}, C.holds S m c cs U n → (∀ s ∈ cs, Same s m m') →
    C.holds S m' c cs U n
  /-- There may be more inputs. -/
  extend : ∀ {S S' m c cs U n}, C.holds S m c cs U n → Extends S S' → C.holds S' m c cs U n
  /-- `fetchEntries` returns a slice of pointers to the entries of the outpoints in the slice at
  RBX. The function may load entries from the database. Nobody changes the scripts of the new
  entries and the slice of pointers, which lie in the ranges `new`. -/
  fetch : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (cs : List (Word × Nat)) (U : OutPoint → Option Coin) (n : Nat) (os : List OutPoint),
    Ready G S r m [(r 4 + 8#64, 32)] cs C.deep (os.length * C.cost (n + os.length)) →
    (∀ s ∈ cs, Able G.base S s) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32) →
    C.holds S m (r 0) cs U n → OutPointsAt G.base S (r 3) os →
    r 1 = BitVec.ofNat 64 os.length → os ≠ [] →
    Leads G.p G.lib ⟨0x7c3aa0#64, r, g, m, fs⟩
      (Returned G ⟨0x7c3aa0#64, r, g, m, fs⟩ ([(r 4 + 8#64, 32)] ++ cs)
        (os.length * C.cost (n + os.length)) fun q heap =>
          q 3 = BitVec.ofNat 64 os.length ∧ q 7 = 0#64 ∧ ∃ cs' new,
            (∀ s ∈ cs', Fresh G.base m heap cs s) ∧ (∀ s ∈ new, Fresh G.base m heap [] s) ∧
            (∀ s ∈ cs', Away s new) ∧
            C.holds (S.keep heap new) heap (r 0) cs' U (n + os.length) ∧
            (q 0, 8 * os.length) ∈ new ∧ ∃ es, os.map U = es.map coinOf ∧
              EntriesAt G.base (S.keep heap new) heap (q 0) cs' es)

end BtcLean.Impl.ISA.X86.Go
