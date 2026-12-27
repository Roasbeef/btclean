import BtcLean.Impl.ISA.RV64.Chain.Go.StateView
import BtcLean.Impl.ISA.Symbolic.Copies
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # The functions of the Go runtime for the states of the deployments on x86-64

  Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary. The bound `total`
  assumes that the random hash function spreads the keys. The contract with the
  same name for RV64 says the same.

  Checked claims: none. This module states a contract.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Fresh Given StateView keyAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The type `map[chainhash.Hash]ThresholdState`. -/
abbrev statesType : Word := 0xa02f40#64

/-- The functions for a map from hashes to states. -/
structure StateLibrary (G : Program) (W : StateView) : Prop where
  /-- More keys take more memory. -/
  mono : Monotone W.total
  /-- Only the ranges of the map matter. -/
  same : ∀ {m m' p ms c}, W.holds m p ms c → (∀ s ∈ ms, Same s m m') → W.holds m' p ms c
  /-- `mapaccess2` says in RBX whether the map at RBX has the key at RCX. The result RAX
  points to the state of the key. -/
  find : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat),
    r 0 = statesType → W.holds m (r 3) ms c →
    Ready G S r m [(r 4 + 8#64, 24)] ((r 1, 32) :: ms) G.deep 0 →
    Shown (reads G.p) 1 (r 1, 32) →
    Leads G.p G.lib ⟨0x410de0#64, r, f, m, fs⟩
      (Returned G ⟨0x410de0#64, r, f, m, fs⟩ [(r 4 + 8#64, 24)] 0 fun q heap =>
        Shown (reads G.p) 1 (q 0, 1) ∧
          (q 3).setWidth 8 = (if (c.lookup (keyAt m (r 1) 32)).isSome then 1#8 else 0#8) ∧
          ∀ s ∈ c.lookup (keyAt m (r 1) 32), readLE heap (q 0) 1 = BitVec.ofNat 64 s)
  /-- `mapassign` returns the address of the state of the key at RCX. The map at RBX has
  the key as soon as the caller has stored a state there. The storage of the map may be
  new. -/
  assign : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat),
    r 0 = statesType → W.holds m (r 3) ms c →
    Ready G S r m [(r 4 + 8#64, 24)] ((r 1, 32) :: ms) G.deep (W.total c.keys.card) →
    (∀ s ∈ ms, Able G.base S s) → Away (r 1, 32) ms → Shown (reads G.p) 1 (r 1, 32) →
    Leads G.p G.lib ⟨0x4110e0#64, r, f, m, fs⟩
      (Returned G ⟨0x4110e0#64, r, f, m, fs⟩ ((r 4 + 8#64, 24) :: ms) (W.total c.keys.card)
        fun q heap => ∃ rest, (∀ s ∈ (q 0, 1) :: rest, Fresh G.base m heap ms s) ∧
          Away (q 0, 1) rest ∧ Owned (reads G.p) (writes G.p) 1 (q 0, 1) ∧
          ∀ (heap' : Memory) (s : Nat), (∀ s ∈ rest, Same s heap heap') →
            readLE heap' (q 0) 1 = BitVec.ofNat 64 s → s < 256 →
            W.holds heap' (r 3) ((q 0, 1) :: rest) (c.insert (keyAt m (r 1) 32) s))

end BtcLean.Impl.ISA.X86.Go
