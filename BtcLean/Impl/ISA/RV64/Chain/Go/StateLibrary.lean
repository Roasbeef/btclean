import BtcLean.Impl.ISA.RV64.Chain.Go.Ready
import BtcLean.Impl.ISA.RV64.Chain.Go.StateView
import BtcLean.Impl.ISA.RV64.WideBlock
import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # The functions of the Go runtime for the states of the deployments

  Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary. The bound `total`
  assumes that the random hash function spreads the keys.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The type `map[chainhash.Hash]ThresholdState`. -/
abbrev statesType : Word := 0x4dbbe0#64

/-- The functions for a map from hashes to states. -/
structure StateLibrary (G : Program) (W : StateView) : Prop where
  /-- More keys take more memory. -/
  mono : Monotone W.total
  /-- Only the ranges of the map matter. -/
  same : ∀ {m m' p ms c}, W.holds m p ms c → (∀ s ∈ ms, Same s m m') → W.holds m' p ms c
  /-- `mapaccess2` says in X11 whether the map at X11 has the key at X12. The result X10
  points to the state of the key. -/
  find : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (c : Finmap fun _ : List (BitVec 8) => Nat),
    r 10 = statesType → W.holds m (r 11) ms c →
    Ready G S r m [(r 2 + 8#64, 24)] ((r 12, 32) :: ms) G.deep 0 →
    Shown G.p.readable 1 (r 12, 32) →
    Leads G.p G.lib ⟨0x1d390#64, r, m⟩
      (Returned G ⟨0x1d390#64, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q heap =>
        Shown G.p.readable 1 (q 10, 1) ∧
          q 11 = (if (c.lookup (keyAt m (r 12) 32)).isSome then 1#64 else 0#64) ∧
          ∀ s ∈ c.lookup (keyAt m (r 12) 32), readLE heap (q 10) 1 = BitVec.ofNat 64 s)
  /-- `mapassign` returns the address of the state of the key at X12. The map at X11 has
  the key as soon as the caller has stored a state there. The storage of the map may be
  new. -/
  assign : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (c : Finmap fun _ : List (BitVec 8) => Nat),
    r 10 = statesType → W.holds m (r 11) ms c →
    Ready G S r m [(r 2 + 8#64, 24)] ((r 12, 32) :: ms) G.deep (W.total c.keys.card) →
    (∀ s ∈ ms, Able G S s) → Away (r 12, 32) ms → Shown G.p.readable 1 (r 12, 32) →
    Leads G.p G.lib ⟨0x1d610#64, r, m⟩
      (Returned G ⟨0x1d610#64, r, m⟩ ((r 2 + 8#64, 24) :: ms) (W.total c.keys.card)
        fun q heap => ∃ rest, (∀ s ∈ (q 10, 1) :: rest, Fresh G m heap ms s) ∧
          Away (q 10, 1) rest ∧ Owned G.p.readable G.p.writable 1 (q 10, 1) ∧
          ∀ (heap' : Memory) (s : Nat), (∀ s ∈ rest, Same s heap heap') →
            readLE heap' (q 10) 1 = BitVec.ofNat 64 s → s < 256 →
            W.holds heap' (r 11) ((q 10, 1) :: rest) (c.insert (keyAt m (r 12) 32) s))

end BtcLean.Impl.ISA.RV64.Go
