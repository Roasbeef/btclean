import BtcLean.Impl.ISA.X86.Chain.BtcdSliceDelete
import BtcLean.Impl.ISA.X86.Chain.BtcdSliceGet
import BtcLean.Impl.ISA.X86.Chain.Go.MapSlice

/-!
  # The contract of btcd's map slice on x86-64

  The coin cache uses its `mapSlice` through `MapSliceLibrary`. The proofs of `get` and
  `delete` give two of its three methods, for the representation `sliceView`. The method
  `put` stays an assumption.

  Checked claims:
  * `sliceMapLibrary`: a proof of `put` is all that the contract still needs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (CoinMapRules CoinMapView Fresh Given keyAt sliceView
  sliceView_rules)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : CoinMapView}

/-- With the functions of the runtime for the maps and a proof of `put`, the map slice meets
its contract. -/
theorem sliceMapLibrary (lib : CoinMapLibrary G V) (del : CoinMapDelete G V)
    (rules : CoinMapRules V)
    (put : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (n : Nat),
      (sliceView G.base.p V).holds m (r 0) ms f n → (∀ s ∈ ms, RV64.Go.Able G.base S s) →
      Linked G.p BtcdCacheAMD64.image m →
      Ready G S r m [(r 4 + 8#64, 64)] ms (G.deep + 160) ((sliceView G.base.p V).total n) →
      Leads G.p G.lib ⟨0x7bc600#64, r, g, m, fs⟩
        (Returned G ⟨0x7bc600#64, r, g, m, fs⟩ ([(r 4 + 8#64, 64)] ++ ms)
          ((sliceView G.base.p V).total n)
          fun _ heap => ∃ ms', (∀ s ∈ ms', Fresh G.base m heap ms s) ∧
            (sliceView G.base.p V).holds heap (r 0) ms'
              (Function.update f (keyAt m (r 4 + 8#64) 36) (some (r 3))) (n + 1))) :
    MapSliceLibrary G (sliceView G.base.p V) (G.deep + 160) where
  toCoinMapRules := sliceView_rules G.base.p rules
  runtime := Nat.le_add_right _ _
  get _ _ _ _ _ _ _ _ map able code spill past ready :=
    leads_sliceGet lib code map able spill past ready
  put := put
  delete _ _ _ _ _ _ _ _ map able code spill past ready :=
    leads_sliceDelete del rules code map able spill past ready

end BtcLean.Impl.ISA.X86.Chain
