import BtcLean.Impl.ISA.RV64.Chain.Go.SetView
import BtcLean.Impl.ISA.Symbolic.Copies
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # The functions of the Go runtime for sets on x86-64

  Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary. The bound
  `total` assumes that the random hash function spreads the keys, because a
  map with many equal hashes grows without a bound.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given SetView keyAt Able Fresh)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The map types without values: the address of the type, the size of a key
and the size of a group of eight slots. The keys are wire.OutPoint and
chainhash.Hash. -/
def setTypes : List (Word × Nat × Nat) := [(0xa0c540#64, 36, 328), (0xa0fc20#64, 32, 272)]

/-- The functions for maps without values. -/
structure SetLibrary (G : Program) (V : SetView) : Prop where
  /-- More keys take more memory. -/
  mono : Monotone V.total
  /-- A map takes at most its bound. -/
  bound : ∀ {t m p ms K c}, V.holds t m p ms K c → c ≤ V.total K.card
  /-- Only the ranges of the map matter. -/
  same : ∀ {t m m' p ms K c}, V.holds t m p ms K c → (∀ s ∈ ms, Same s m m') →
    V.holds t m' p ms K c
  /-- The compiler sets up a small map without the runtime. The header at `p`
  has a pointer to an empty group at `d`. Its second word is any number. -/
  empty : ∀ {t k g m p d}, (t, k, g) ∈ setTypes → Apart (p, 48) (d, g) → readLE m p 8 = 0#64 →
    readLE m (p + 16#64) 8 = d → Zeros m (p + 24#64) 24 →
    readLE m d 8 = 0x8080808080808080#64 → Zeros m (d + 8#64) (g - 8) →
    V.holds t m p [(p, 48), (d, g)] ∅ 0
  /-- `mapaccess2` says in RBX whether the map at RBX has the key at RCX. -/
  find : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (k g : Nat)
      (ms : List (Word × Nat)) (K : Finset (List (BitVec 8))) (c : Nat),
    (r 0, k, g) ∈ setTypes → V.holds (r 0) m (r 3) ms K c →
    Ready G S r m [(r 4 + 8#64, 24)] ((r 1, k) :: ms) G.deep 0 →
    Shown (reads G.p) 1 (r 1, k) →
    Leads G.p G.lib ⟨0x411140#64, r, f, m, fs⟩
      (Returned G ⟨0x411140#64, r, f, m, fs⟩ [(r 4 + 8#64, 24)] 0 fun q _ =>
        (q 3).setWidth 8 = if keyAt m (r 1) k ∈ K then 1#8 else 0#8)
  /-- `mapassign` adds the key at RCX to the map at RBX. The result points to
  the empty value of the key. -/
  insert : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (k g : Nat)
      (ms : List (Word × Nat)) (K : Finset (List (BitVec 8))) (c : Nat),
    (r 0, k, g) ∈ setTypes → V.holds (r 0) m (r 3) ms K c →
    Ready G S r m [(r 4 + 8#64, 24)] ((r 1, k) :: ms) G.deep (V.total (K.card + 1) - c) →
    (∀ s ∈ ms, Able G.base S s) → Away (r 1, k) ms → Shown (reads G.p) 1 (r 1, k) →
    Leads G.p G.lib ⟨0x411440#64, r, f, m, fs⟩
      (Returned G ⟨0x411440#64, r, f, m, fs⟩ ((r 4 + 8#64, 24) :: ms) (V.total (K.card + 1) - c)
        fun q heap => ∃ new c', V.holds (r 0) heap (r 3) (ms ++ new)
            (insert (keyAt m (r 1) k) K) c' ∧ c ≤ c' ∧
          G.heap.room m ≤ G.heap.room heap + (c' - c) ∧
          (∀ s ∈ new, Fresh G.base m heap [] s) ∧ Shown (reads G.p) 1 (q 0, 1))

end BtcLean.Impl.ISA.X86.Go
