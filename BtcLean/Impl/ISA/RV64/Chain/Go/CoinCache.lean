import BtcLean.Impl.ISA.BlockRules.CoinLoad
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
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

/-- How btcd stores the unspent coins. -/
structure CacheView where
  /-- The utxoCache at `c` and its database have the coins `U`. The parts that can change lie in
  the ranges `cs`. All scripts are inputs. The cache has at most `n` entries. -/
  holds : (S : Given) → (m : Memory) → (c : Word) → (cs : List (Word × Nat)) →
    (U : OutPoint → Option Coin) → (n : Nat) → Prop
  /-- Loading an entry takes at most this much from the heap for a cache with `n` entries. -/
  cost : Nat → Nat
  /-- The functions need this much stack. -/
  deep : Nat

/-- The slice at `a` has these outpoints. No function changes it. -/
structure OutPointsAt (G : Program) (S : Given) (a : Word) (os : List OutPoint) : Prop where
  /-- It can be read. -/
  shown : Shown G.p.readable 4 (a, 36 * os.length)
  /-- No function changes it. -/
  own : Within S.I (a, 36 * os.length)
  /-- The outpoints. -/
  keys : ∀ (i : Nat) (lt : i < os.length),
    keyAt S.start (a + BitVec.ofNat 64 (36 * i)) 36 = spendKey os[i]
  /-- Their number is small. -/
  few : os.length < 2 ^ 31

variable {G : Program} {S : Given} {m : Memory} {a : Word} {os : List OutPoint} {i : Nat}

/-- The place of one of the outpoints. -/
theorem OutPointsAt.at_ (h : OutPointsAt G S a os) (lt : i < os.length)
    (still : Still S.I S.start m) :
    Within S.I (a + BitVec.ofNat 64 (36 * i), 36) ∧
      Shown G.p.readable 1 (a + BitVec.ofNat 64 (36 * i), 36) ∧
      keyAt m (a + BitVec.ofNat 64 (36 * i)) 36 = spendKey os[i] := by
  have few := h.few
  have off : (BitVec.ofNat 64 (36 * i) - 0).toNat = 36 * i := by
    simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, BitVec.toNat_ofNat]
    omega
  have near : (BitVec.ofNat 64 (36 * i) - 0).toNat + 36 ≤ 36 * os.length := by omega
  have own : Within S.I (a + BitVec.ofNat 64 (36 * i), 36) := h.own.part (part_of .add .base near)
  exact ⟨own, ⟨Nat.mod_one _, span_of .add .base near h.shown.read⟩,
    (key_same fun x hit => still x (own x hit)).trans (h.keys i lt)⟩

/-- The pointer `a` is nil, or it points to this entry. -/
def EntryAt (G : Program) (S : Given) (m : Memory) (a : Word) (e : Option CoinEntry) : Prop :=
  match e with
  | none => a = 0#64
  | some e => CoinEntryAt G S m a e

/-- The slice at `d` has the pointers to these entries, which lie in the ranges `cs`. No function
changes the slice. -/
structure EntriesAt (G : Program) (S : Given) (m : Memory) (d : Word) (cs : List (Word × Nat))
    (es : List (Option CoinEntry)) : Prop where
  /-- The slice can be read. -/
  shown : Shown G.p.readable 8 (d, 8 * es.length)
  /-- No function changes it. -/
  own : Within S.I (d, 8 * es.length)
  /-- The entries. -/
  entries : ∀ (i : Nat) (lt : i < es.length),
    EntryAt G S m (S.data (d + BitVec.ofNat 64 (8 * i))) es[i]
  /-- They lie in the ranges. -/
  mem : ∀ (i : Nat) (lt : i < es.length), es[i].isSome →
    (S.data (d + BitVec.ofNat 64 (8 * i)), 40) ∈ cs

/-- The entries stay while their memory does. -/
theorem EntriesAt.same {heap : Memory} {d : Word} {cs : List (Word × Nat)}
    {es : List (Option CoinEntry)} (h : EntriesAt G S m d cs es)
    (same : ∀ s ∈ cs, Same s m heap) : EntriesAt G S heap d cs es :=
  { h with
    entries := fun i lt => by
      have here := h.entries i lt
      have mem := h.mem i lt
      cases at_ : es[i] with
      | none => rwa [at_] at here
      | some e =>
        rw [at_] at here mem
        exact CoinEntryAt.same here (same _ (mem rfl)) }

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
