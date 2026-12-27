import BtcLean.Impl.ISA.BlockRules.CoinLoad
import BtcLean.Impl.ISA.RV64.Chain.Go.CacheView
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.EntriesAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
import BtcLean.Impl.ISA.RV64.Chain.Go.OutPointsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Ready

/-!
  # The coin cache of btcd

  btcd keeps the unspent coins in a database and in a cache above it. The proofs about the
  views do not look inside the cache. They only use a relation between the memory and the coins.

  Each field of `CacheLibrary` is the theorem that a proof of the machine code of the
  function would give. The addresses are those of the linked binary. The fields assume that the
  database works.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Wide

variable {G : Program} {S : Given} {m : Memory} {a : Word} {os : List OutPoint} {i : Nat}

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
  X11. The function may load entries from the database. Nobody changes the scripts of the new
  entries and the slice of pointers, which lie in the ranges `new`. -/
  fetch : ∀ (S : Given) (r : Nat → Word) (m : Memory) (cs : List (Word × Nat))
      (U : OutPoint → Option Coin) (n : Nat) (os : List OutPoint),
    Ready G S r m [(r 2 + 8#64, 32)] cs C.deep (os.length * C.cost (n + os.length)) →
    (∀ s ∈ cs, Able G S s) → Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32) →
    C.holds S m (r 10) cs U n → OutPointsAt G S (r 11) os →
    r 12 = BitVec.ofNat 64 os.length → os ≠ [] →
    Leads G.p G.lib ⟨0x2efc10#64, r, m⟩
      (Returned G ⟨0x2efc10#64, r, m⟩ ([(r 2 + 8#64, 32)] ++ cs)
        (os.length * C.cost (n + os.length)) fun q heap =>
          q 11 = BitVec.ofNat 64 os.length ∧ q 13 = 0#64 ∧ ∃ cs' new,
            (∀ s ∈ cs', Fresh G m heap cs s) ∧ (∀ s ∈ new, Fresh G m heap [] s) ∧
            (∀ s ∈ cs', Away s new) ∧
            C.holds (S.keep heap new) heap (r 10) cs' U (n + os.length) ∧
            (q 10, 8 * os.length) ∈ new ∧ ∃ es, os.map U = es.map coinOf ∧
              EntriesAt G (S.keep heap new) heap (q 10) cs' es)

end BtcLean.Impl.ISA.RV64.Go
