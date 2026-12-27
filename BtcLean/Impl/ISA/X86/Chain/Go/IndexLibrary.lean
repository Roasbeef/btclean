import BtcLean.Impl.ISA.RV64.Chain.Go.IndexView
import BtcLean.Impl.ISA.RV64.Chain.Go.SetView
import BtcLean.Impl.ISA.Symbolic.Copies
import BtcLean.Impl.ISA.X86.Chain.Go.Ready
import BtcLean.Impl.ISA.X86.Chain.Go.Returned

/-!
  # The functions of the Go runtime for the block index

  Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary. The bound `total`
  assumes that the random hash function spreads the keys.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Fresh Given IndexView keyAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The type `map[chainhash.Hash]*blockNode`. -/
abbrev nodesType : Word := 0xa02d40#64

/-- The type `map[*blockNode]struct{}`. -/
abbrev marksType : Word := 0xa02dc0#64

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
  count : ∀ {m d hs K}, V.marks m d hs K → d ≠ 0#64 ∧ Shown (reads G.p) 8 (d, 8) ∧
    (∃ s ∈ hs, Part (d, 8) s) ∧ (readLE m d 8 = 0#64 ↔ K = ∅)
  /-- The first word of an iterator points to the next key. It is zero at the
  end. -/
  key : ∀ {m a hs todo}, V.visits m a hs todo → match todo with
    | [] => readLE m a 8 = 0#64
    | x :: _ => readLE m a 8 ≠ 0#64 ∧ Shown (reads G.p) 8 (readLE m a 8, 8) ∧
      readLE m (readLE m a 8) 8 = x
  /-- `mapaccess1` returns the address of the value of the key at RCX. The value
  is zero if the map at RBX does not have the key. -/
  find : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (f : List (BitVec 8) → Word) (n : Nat),
    r 0 = nodesType → V.nodes m (r 3) ms f n →
    Ready G S r m [(r 4 + 8#64, 24)] ((r 1, 32) :: ms) G.deep 0 →
    Shown (reads G.p) 1 (r 1, 32) →
    Leads G.p G.lib ⟨0x410b20#64, r, g, m, fs⟩
      (Returned G ⟨0x410b20#64, r, g, m, fs⟩ [(r 4 + 8#64, 24)] 0 fun q heap =>
        Shown (reads G.p) 8 (q 0, 8) ∧ readLE heap (q 0) 8 = f (keyAt m (r 1) 32))
  /-- `mapassign` returns the address of the value of the key at RCX. The map at
  RBX has the key as soon as the caller has stored a value there. The storage
  of the map may be new. -/
  assign : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (f : List (BitVec 8) → Word) (n : Nat),
    r 0 = nodesType → V.nodes m (r 3) ms f n →
    Ready G S r m [(r 4 + 8#64, 24)] ((r 1, 32) :: ms) G.deep (V.total n) →
    (∀ s ∈ ms, Able G.base S s) → Away (r 1, 32) ms → Shown (reads G.p) 1 (r 1, 32) →
    Leads G.p G.lib ⟨0x4110e0#64, r, g, m, fs⟩
      (Returned G ⟨0x4110e0#64, r, g, m, fs⟩ ((r 4 + 8#64, 24) :: ms) (V.total n) fun q heap =>
        ∃ rest, (∀ s ∈ (q 0, 8) :: rest, Fresh G.base m heap ms s) ∧ Away (q 0, 8) rest ∧
          Owned (reads G.p) (writes G.p) 8 (q 0, 8) ∧
          ∀ (heap' : Memory) (w : Word), (∀ s ∈ rest, Same s heap heap') →
            readLE heap' (q 0) 8 = w →
            V.nodes heap' (r 3) ((q 0, 8) :: rest)
              (Function.update f (keyAt m (r 1) 32) w) (n + 1))
  /-- `mapassign_fast64ptr` adds the address in RCX to the set at RBX. The result
  points to the empty value of the key. -/
  mark : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
    (hs : List (Word × Nat)) (K : Finset Word),
    r 0 = marksType → V.marks m (r 3) hs K →
    Ready G S r m [(r 4 + 8#64, 24)] hs G.deep (V.total K.card) → (∀ s ∈ hs, Able G.base S s) →
    Leads G.p G.lib ⟨0x4126a0#64, r, g, m, fs⟩
      (Returned G ⟨0x4126a0#64, r, g, m, fs⟩ ((r 4 + 8#64, 24) :: hs) (V.total K.card) fun q heap =>
        Shown (reads G.p) 1 (q 0, 1) ∧ ∃ hs', (∀ s ∈ hs', Fresh G.base m heap hs s) ∧
          V.marks heap (r 3) hs' (insert (r 1) K))
  /-- `makemap_small` returns an empty set. -/
  small : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word), Ready G S r m []
    [] G.deep G.fee →
    Leads G.p G.lib ⟨0x486580#64, r, g, m, fs⟩
      (Returned G ⟨0x486580#64, r, g, m, fs⟩ [] G.fee fun q heap =>
        ∃ hs, (∀ s ∈ hs, Fresh G.base m heap [] s) ∧ V.marks heap (q 0) hs ∅)
  /-- `mapIterStart` sets up the iterator at RCX for the set at RBX. It visits keys
  of the set. -/
  start : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
    (hs : List (Word × Nat)) (K : Finset Word),
    r 0 = marksType → V.marks m (r 3) hs K →
    Ready G S r m [(r 4 + 8#64, 24), (r 1, 96)] hs G.deep 0 →
    Owned (reads G.p) (writes G.p) 8 (r 1, 96) → Zeros m (r 1) 96 →
    Leads G.p G.lib ⟨0x422300#64, r, g, m, fs⟩
      (Returned G ⟨0x422300#64, r, g, m, fs⟩ [(r 4 + 8#64, 24), (r 1, 96)] 0 fun _ heap =>
        ∃ todo, (∀ x ∈ todo, x ∈ K) ∧ V.visits heap (r 1) hs todo)
  /-- `mapIterNext` goes on to the next key. -/
  next : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
    (hs : List (Word × Nat)) (x : Word)
      (todo : List Word),
    V.visits m (r 0) hs (x :: todo) →
    Ready G S r m [(r 4 + 8#64, 8), (r 0, 96)] hs G.deep 0 →
    Owned (reads G.p) (writes G.p) 8 (r 0, 96) →
    Leads G.p G.lib ⟨0x422360#64, r, g, m, fs⟩
      (Returned G ⟨0x422360#64, r, g, m, fs⟩ [(r 4 + 8#64, 8), (r 0, 96)] 0 fun _ heap =>
        V.visits heap (r 0) hs todo)

end BtcLean.Impl.ISA.X86.Go
