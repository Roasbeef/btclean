import Shrincs.CacheRep

/-!
  # The root of a new node cache

  Before attaching a cache to a parsed key, Go compares the freshly
  computed root with the one the wire encoding supplied.

  Checked claims:
  - `freshCache_ownCache` retains all cache resources after checking the root.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A freshly constructed cache holds the FXMSS root computed from its seeds. -/
noncomputable def freshCache (st : Structure) (sk pkSeed : List UInt8) (p : Loc) : IProp GF :=
  iprop(∃ nc : nodeCache, p ↦ nc ∗ ⌜nc.mu' = zeroValDef ∧
    nc.root' = array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk 0 255 pkSeed
      (decide (st.Shape' = W8 1)) st.Depth'.toNat))⌝ ∗ cacheMaps st sk pkSeed nc)

/-- After construction the cache can be used for signing at its non-null address. -/
theorem freshCache_ownCache (st : Structure) (sk pkSeed : List UInt8) (p : Loc) :
    freshCache (GF := GF) st sk pkSeed p ⊢ ⌜p ≠ null⌝ ∗ ownCache st sk pkSeed p := by
  unfold freshCache ownCache
  iintro ⟨%nc, Hnc, %he, Hmaps⟩
  ihave %hn := typedPointsto_not_null _ _ _ $$ Hnc
  isplit
  · ipureintro; exact hn
  iexists nc
  iframe
  ipureintro; exact he.1

end ShrincsGo
end Perennial
