import BtcLean.Impl.ISA.RV64.Chain.BtcdSliceDelete
import BtcLean.Impl.ISA.RV64.Chain.BtcdSliceGet
import BtcLean.Impl.ISA.RV64.Chain.Go.MapSlice

/-!
  # The contract of btcd's map slice on RV64

  The coin cache uses its `mapSlice` through `MapSliceLibrary`. The proofs of `get` and
  `delete` give two of its three methods, for the representation `sliceView`. The method
  `put` stays an assumption.

  Checked claims:
  * `sliceMapLibrary`: a proof of `put` is all that the contract still needs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : CoinMapView}

/-- With the runtime maps of the coins and a proof of `put`, the map slice meets its
contract. -/
theorem sliceMapLibrary (lib : CoinMapLibrary G V) (del : CoinMapDelete G V)
    (rules : CoinMapRules V)
    (put : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (f : List (BitVec 8) → Option Word) (n : Nat),
      (sliceView G.p V).holds m (r 10) ms f n → (∀ s ∈ ms, Able G S s) →
      Linked G.p BtcdCacheRV64.image m →
      Ready G S r m [(r 2 + 8#64, 64)] ms (G.deep + 128) ((sliceView G.p V).total n) →
      Leads G.p G.lib ⟨0x2f4488#64, r, m⟩
        (Returned G ⟨0x2f4488#64, r, m⟩ ([(r 2 + 8#64, 64)] ++ ms) ((sliceView G.p V).total n)
          fun _ heap => ∃ ms', (∀ s ∈ ms', Fresh G m heap ms s) ∧
            (sliceView G.p V).holds heap (r 10) ms'
              (Function.update f (keyAt m (r 2 + 8#64) 36) (some (r 11))) (n + 1))) :
    MapSliceLibrary G (sliceView G.p V) (G.deep + 128) where
  toCoinMapRules := sliceView_rules G.p rules
  runtime := Nat.le_add_right _ _
  get _ _ _ _ _ _ map able code jumps spill ready :=
    leads_sliceGet lib code jumps map able spill ready
  put := put
  delete _ _ _ _ _ _ map able code jumps spill ready :=
    leads_sliceDelete del rules code jumps map able spill ready

end BtcLean.Impl.ISA.RV64.Chain
