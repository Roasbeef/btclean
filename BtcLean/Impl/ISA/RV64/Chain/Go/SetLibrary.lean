import BtcLean.Impl.ISA.RV64.Chain.Go.Ready
import BtcLean.Impl.ISA.RV64.Chain.Go.SetView
import BtcLean.Impl.ISA.RV64.WideBlock
import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # The functions of the Go runtime for sets

  Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary. The bound
  `total` assumes that the random hash function spreads the keys, because a
  map with many equal hashes grows without a bound.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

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
  /-- `mapaccess2` says in X11 whether the map at X11 has the key at X12. -/
  find : ∀ (S : Given) (r : Nat → Word) (m : Memory) (k g : Nat) (ms : List (Word × Nat))
      (K : Finset (List (BitVec 8))) (c : Nat),
    (r 10, k, g) ∈ setTypes → V.holds (r 10) m (r 11) ms K c →
    Ready G S r m [(r 2 + 8#64, 24)] ((r 12, k) :: ms) G.deep 0 →
    Shown G.p.readable 1 (r 12, k) →
    Leads G.p G.lib ⟨0x1d648#64, r, m⟩
      (Returned G ⟨0x1d648#64, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q _ =>
        q 11 = if keyAt m (r 12) k ∈ K then 1#64 else 0#64)
  /-- `mapassign` adds the key at X12 to the map at X11. The result points to
  the empty value of the key. -/
  insert : ∀ (S : Given) (r : Nat → Word) (m : Memory) (k g : Nat) (ms : List (Word × Nat))
      (K : Finset (List (BitVec 8))) (c : Nat),
    (r 10, k, g) ∈ setTypes → V.holds (r 10) m (r 11) ms K c →
    Ready G S r m [(r 2 + 8#64, 24)] ((r 12, k) :: ms) G.deep (V.total (K.card + 1) - c) →
    (∀ s ∈ ms, Able G S s) → Away (r 12, k) ms → Shown G.p.readable 1 (r 12, k) →
    Leads G.p G.lib ⟨0x1d8c8#64, r, m⟩
      (Returned G ⟨0x1d8c8#64, r, m⟩ ((r 2 + 8#64, 24) :: ms) (V.total (K.card + 1) - c)
        fun q heap => ∃ new c', V.holds (r 10) heap (r 11) (ms ++ new)
            (insert (keyAt m (r 12) k) K) c' ∧ c ≤ c' ∧
          G.heap.room m ≤ G.heap.room heap + (c' - c) ∧ (∀ s ∈ new, Fresh G m heap [] s) ∧
          Shown G.p.readable 1 (q 10, 1))

end BtcLean.Impl.ISA.RV64.Go
