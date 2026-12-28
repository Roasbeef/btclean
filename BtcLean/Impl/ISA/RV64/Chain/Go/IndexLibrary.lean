import BtcLean.Impl.ISA.RV64.Chain.Go.IndexView
import BtcLean.Impl.ISA.RV64.Chain.Go.Ready
import BtcLean.Impl.ISA.RV64.Chain.Go.SetView
import BtcLean.Impl.ISA.RV64.WideBlock
import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # The functions of the Go runtime for the block index

  Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary. The bound `total`
  assumes that the random hash function spreads the keys.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The type `map[chainhash.Hash]*blockNode`. -/
abbrev nodesType : Word := 0x4ec3a0#64

/-- The type `map[*blockNode]struct{}`. -/
abbrev marksType : Word := 0x4ec420#64

/-- The functions for the two maps of the index. -/
structure IndexLibrary (G : Program) (V : IndexView) : Prop where
  /-- More keys take more memory. -/
  mono : Monotone V.total
  /-- Only the ranges of the map matter. -/
  nodes_same : ∀ {m m' p ms f n}, V.nodes m p ms f n → (∀ s ∈ ms, Same s m m') →
    V.nodes m' p ms f n
  /-- Only the ranges of the set matter. -/
  marks_same : ∀ {m m' d hs K}, V.marks m d hs K → (∀ s ∈ hs, Same s m m') → V.marks m' d hs K
  /-- Only the iterator and the ranges of the set matter. -/
  visits_same : ∀ {m m' a hs todo}, V.visits m a hs todo → Same (a, 96) m m' →
    (∀ s ∈ hs, Same s m m') → V.visits m' a hs todo
  /-- The first word of a set is the number of its keys. -/
  count : ∀ {m d hs K}, V.marks m d hs K → d ≠ 0#64 ∧ Shown G.p.readable 8 (d, 8) ∧
    (∃ s ∈ hs, Part (d, 8) s) ∧ (readLE m d 8 = 0#64 ↔ K = ∅)
  /-- The first word of an iterator points to the next key. It is zero at the
  end. -/
  key : ∀ {m a hs todo}, V.visits m a hs todo → match todo with
    | [] => readLE m a 8 = 0#64
    | x :: _ => readLE m a 8 ≠ 0#64 ∧ Shown G.p.readable 8 (readLE m a 8, 8) ∧
      readLE m (readLE m a 8) 8 = x
  /-- `mapaccess1` returns the address of the value of the key at X12. The value
  is zero if the map at X11 does not have the key. -/
  find : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (f : List (BitVec 8) → Word) (n : Nat),
    r 10 = nodesType → V.nodes m (r 11) ms f n →
    Ready G S r m [(r 2 + 8#64, 24)] ((r 12, 32) :: ms) G.deep 0 →
    Shown G.p.readable 1 (r 12, 32) →
    Leads G.p G.lib ⟨0x1d3d0#64, r, m⟩
      (Returned G ⟨0x1d3d0#64, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q heap =>
        Shown G.p.readable 8 (q 10, 8) ∧ readLE heap (q 10) 8 = f (keyAt m (r 12) 32))
  /-- `mapassign` returns the address of the value of the key at X12. The map at
  X11 has the key as soon as the caller has stored a value there. The storage
  of the map may be new. -/
  assign : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (f : List (BitVec 8) → Word) (n : Nat),
    r 10 = nodesType → V.nodes m (r 11) ms f n →
    Ready G S r m [(r 2 + 8#64, 24)] ((r 12, 32) :: ms) G.deep (V.total n) →
    (∀ s ∈ ms, Able G S s) → Away (r 12, 32) ms → Shown G.p.readable 1 (r 12, 32) →
    Leads G.p G.lib ⟨0x1d8c8#64, r, m⟩
      (Returned G ⟨0x1d8c8#64, r, m⟩ ((r 2 + 8#64, 24) :: ms) (V.total n) fun q heap =>
        ∃ rest, (∀ s ∈ (q 10, 8) :: rest, Fresh G m heap ms s) ∧ Away (q 10, 8) rest ∧
          Owned G.p.readable G.p.writable 8 (q 10, 8) ∧
          ∀ (heap' : Memory) (w : Word), (∀ s ∈ rest, Same s heap heap') →
            readLE heap' (q 10) 8 = w →
            V.nodes heap' (r 11) ((q 10, 8) :: rest)
              (Function.update f (keyAt m (r 12) 32) w) (n + 1))
  /-- `mapassign_fast64ptr` adds the address in X12 to the set at X11. The result
  points to the empty value of the key. -/
  mark : ∀ (S : Given) (r : Nat → Word) (m : Memory) (hs : List (Word × Nat)) (K : Finset Word),
    r 10 = marksType → V.marks m (r 11) hs K →
    Ready G S r m [(r 2 + 8#64, 24)] hs G.deep (V.total K.card) → (∀ s ∈ hs, Able G S s) →
    Leads G.p G.lib ⟨0x1ed30#64, r, m⟩
      (Returned G ⟨0x1ed30#64, r, m⟩ ((r 2 + 8#64, 24) :: hs) (V.total K.card) fun q heap =>
        Shown G.p.readable 1 (q 10, 1) ∧ ∃ hs', (∀ s ∈ hs', Fresh G m heap hs s) ∧
          V.marks heap (r 11) hs' (insert (r 12) K))
  /-- `makemap_small` returns an empty set. -/
  small : ∀ (S : Given) (r : Nat → Word) (m : Memory), Ready G S r m [] [] G.deep G.fee →
    Leads G.p G.lib ⟨0x7a970#64, r, m⟩
      (Returned G ⟨0x7a970#64, r, m⟩ [] G.fee fun q heap =>
        ∃ hs, (∀ s ∈ hs, Fresh G m heap [] s) ∧ V.marks heap (q 10) hs ∅)
  /-- `mapIterStart` sets up the iterator at X12 for the set at X11. It visits keys
  of the set. -/
  start : ∀ (S : Given) (r : Nat → Word) (m : Memory) (hs : List (Word × Nat)) (K : Finset Word),
    r 10 = marksType → V.marks m (r 11) hs K →
    Ready G S r m [(r 2 + 8#64, 24), (r 12, 96)] hs G.deep 0 →
    Owned G.p.readable G.p.writable 8 (r 12, 96) → Zeros m (r 12) 96 →
    Leads G.p G.lib ⟨0x2a4c8#64, r, m⟩
      (Returned G ⟨0x2a4c8#64, r, m⟩ [(r 2 + 8#64, 24), (r 12, 96)] 0 fun _ heap =>
        ∃ todo, (∀ x ∈ todo, x ∈ K) ∧ V.visits heap (r 12) hs todo)
  /-- `mapIterNext` goes on to the next key. -/
  next : ∀ (S : Given) (r : Nat → Word) (m : Memory) (hs : List (Word × Nat)) (x : Word)
      (todo : List Word),
    V.visits m (r 10) hs (x :: todo) →
    Ready G S r m [(r 2 + 8#64, 8), (r 10, 96)] hs G.deep 0 →
    Owned G.p.readable G.p.writable 8 (r 10, 96) →
    Leads G.p G.lib ⟨0x2a510#64, r, m⟩
      (Returned G ⟨0x2a510#64, r, m⟩ [(r 2 + 8#64, 8), (r 10, 96)] 0 fun _ heap =>
        V.visits heap (r 10) hs todo)

end BtcLean.Impl.ISA.RV64.Go
