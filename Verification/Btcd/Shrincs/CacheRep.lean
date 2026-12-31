import Shrincs.CacheMap
import Shrincs.BalancedCacheRep

/-!
  # Ownership of the FXMSS node cache

  On prescribed layouts the cache holds either the single balanced subtree or
  the two children at every level of the unbalanced spine. The zero-depth tree
  needs no lookup. The mutex guards the maps and any mutable subtree state.

  Checked claims:
  - `nodeCache_fields` separates the mutex from the payload of the node cache.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

variable [GooseExts]

/-- The fixed map contains each spine node and the leaf on its right. -/
def fixedRows (st : Structure) (sk pkSeed : List UInt8) (fixed : GMap nodePos node) : Prop :=
  ∀ d : Nat, 1 ≤ d → d ≤ st.Depth'.toNat → ∀ i : Nat, i ≤ 1 →
    fixed !! nodePos.mk (W8 (d : Int)) (W64 (i : Int)) =
      some (array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk i (255 - d)
        pkSeed (decide (st.Shape' = W8 1)) st.Depth'.toNat)))

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The leaf layout selects the appropriate cached map. -/
noncomputable def cacheMaps (st : Structure) (sk pkSeed : List UInt8)
    (nc : nodeCache) : IProp GF :=
  iprop(∃ (fixed : GMap nodePos node) (balanced : GMap nodePos Loc),
    ownMap nc.fixed' (DFrac.own 1) fixed ∗ ownMap nc.balanced' (DFrac.own 1) balanced ∗
    if st.Shape' = W8 1 ∧ st.Depth' ≠ W8 0 then
      ∃ bc, ⌜balanced !! nodePos.mk (W8 0) (W64 0) = some bc⌝ ∗ ownBalanced st sk pkSeed bc
    else ⌜fixedRows st sk pkSeed fixed⌝)

/-- An exclusively owned cache has an unlocked mutex and all required nodes. -/
noncomputable def ownCache (st : Structure) (sk pkSeed : List UInt8) (p : Loc) : IProp GF :=
  iprop(∃ nc : nodeCache, p ↦ nc ∗ ⌜nc.mu' = zeroValDef⌝ ∗ cacheMaps st sk pkSeed nc)

/-- A cache pointer owns the four translated fields at a non-null address. -/
theorem nodeCache_fields [sync.Assumptions] (K : ShrincsCode) (CC : CacheCode)
    (p : Loc) (nc : nodeCache) :
    (p ↦ nc : IProp GF) ⊣⊢
      (structFieldRef nodeCache go!"mu" p ↦ nc.mu' ∗
       structFieldRef nodeCache go!"root" p ↦ nc.root' ∗
       structFieldRef nodeCache go!"fixed" p ↦ nc.fixed' ∗
       structFieldRef nodeCache go!"balanced" p ↦ nc.balanced' ∗ ⌜p ≠ null⌝) := by
  have := K.node_type; have := CC.nodeCache_type; have := CC.nodePos_type
  have := CC.balancedCache_type; have := CC.subtreeBuild_type
  rw [typedPointsto_unseal_eq]
  simp only [typedPointstoDef]
  constructor
  · iintro ⟨⟨Hm, Hr, Hf, Hb, -⟩, %Hn⟩
    iframe
    ipureintro; exact Hn
  · iintro ⟨Hm, Hr, Hf, Hb, %Hn⟩
    isplitl
    · iframe
    · ipureintro; exact Hn

end ShrincsGo
end Perennial
