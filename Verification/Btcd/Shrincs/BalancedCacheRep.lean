import Shrincs.CacheCode
import Shrincs.FxmssSubtree
import Perennial.Golang.Theory.Chan.Idioms.Bag

/-!
  # Ownership of a balanced FXMSS cache

  The cache retains the top rows and the current bottom subtree. A background
  build has its own one-slot channel. A message on that channel transfers
  the rows for the requested subtree, even if the signer has moved on.

  Checked claims:
  * `ownBalanced_top` reads the root while preserving the cache.
  * `balancedCache_fields` separates the immutable geometry from mutable fields.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A subtree stores all levels from its root through level `p`. -/
noncomputable def cachedRows (st : Structure) (sk pkSeed : List UInt8)
    (i d p : Nat) (rows : GoSlice) : IProp GF :=
  iprop(∃ (rl : List GoSlice) (root : GoSlice),
    rows ↦*□ rl ∗ ⌜rl[0]? = some root⌝ ∗
    root ↦*□ [array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk i
      (255 - d) pkSeed true st.Depth'.toNat))] ∗
    rowsBelow rl 0 p (fun j k => BtcLean.Shrincs.fxmssNode sk (i * 2 ^ j + k)
      (255 - (d + j)) pkSeed true st.Depth'.toNat))

/-- A pending build's immutable fields identify the channel and the subtree
whose rows the worker sends on it. -/
noncomputable def pendingRows (st : Structure) (sk pkSeed : List UInt8)
    (split bottom : w8) (next : Loc) : IProp GF :=
  if next = null then iprop(True) else
  iprop(∃ (i : w64) (done : Loc) (γ : ChanNames),
    structFieldRef subtreeBuild go!"subIndex" next ↦□ i ∗
    structFieldRef subtreeBuild go!"done" next ↦□ done ∗
    isChanBag γ done (cachedRows st sk pkSeed i.toNat split.toNat bottom.toNat))

/-- Only the current subtree and the outstanding prefetch can change. The
background worker can always read the root coordinates and tree geometry. -/
noncomputable def balancedGeometry (st : Structure) (bc : Loc) (split bottom : w8) : IProp GF :=
  iprop(structFieldRef balancedCache go!"rootIndex" bc ↦□ W64 0 ∗
    structFieldRef balancedCache go!"rootDepth" bc ↦□ W8 0 ∗
    structFieldRef balancedCache go!"levels" bc ↦□ st.Depth' ∗
    structFieldRef balancedCache go!"split" bc ↦□ split ∗
    structFieldRef balancedCache go!"bottom" bc ↦□ bottom)

/-- A prescribed balanced cache has fixed root coordinates, immutable top rows,
the bottom subtree at its current index and at most one pending prefetch. -/
noncomputable def ownBalanced (st : Structure) (sk pkSeed : List UInt8) (bc : Loc) : IProp GF :=
  iprop(∃ (split bottom : w8) (top sub : GoSlice) (i : w64) (next : Loc),
    ⌜split.toNat + bottom.toNat = st.Depth'.toNat⌝ ∗
    balancedGeometry st bc split bottom ∗
    structFieldRef balancedCache go!"top" bc ↦□ top ∗
    structFieldRef balancedCache go!"sub" bc ↦ sub ∗
    structFieldRef balancedCache go!"subIndex" bc ↦ i ∗
    structFieldRef balancedCache go!"next" bc ↦ next ∗
    cachedRows st sk pkSeed 0 0 split.toNat top ∗
    cachedRows st sk pkSeed i.toNat split.toNat bottom.toNat sub ∗
    pendingRows st sk pkSeed split bottom next)

/-- Splitting a balanced cache exposes the five geometry fields, its top and
bottom rows, its current subtree index and the prefetch pointer. -/
theorem balancedCache_fields (K : CacheCode) (bc : Loc) (c : balancedCache) (dq : DFrac) :
    (bc ↦{dq} c : IProp GF) ⊣⊢
      (structFieldRef balancedCache go!"rootIndex" bc ↦{dq} c.rootIndex' ∗
        structFieldRef balancedCache go!"rootDepth" bc ↦{dq} c.rootDepth' ∗
        structFieldRef balancedCache go!"levels" bc ↦{dq} c.levels' ∗
        structFieldRef balancedCache go!"split" bc ↦{dq} c.split' ∗
        structFieldRef balancedCache go!"bottom" bc ↦{dq} c.bottom' ∗
        structFieldRef balancedCache go!"top" bc ↦{dq} c.top' ∗
        structFieldRef balancedCache go!"sub" bc ↦{dq} c.sub' ∗
        structFieldRef balancedCache go!"subIndex" bc ↦{dq} c.subIndex' ∗
        structFieldRef balancedCache go!"next" bc ↦{dq} c.next' ∗ ⌜bc ≠ null⌝) := by
  have := K.balancedCache_type
  rw [typedPointsto_unseal_eq]
  simp only [typedPointstoDef]
  constructor
  · iintro ⟨⟨Ha, Hb, Hc, Hd, He, Hf, Hg, Hh, Hi, -⟩, %Hn⟩
    iframe
    ipureintro; exact Hn
  · iintro ⟨Ha, Hb, Hc, Hd, He, Hf, Hg, Hh, Hi, %Hn⟩
    isplitl
    · iframe
    · ipureintro; exact Hn

/-- The top-left entry of a balanced cache is the root of the prescribed tree. -/
theorem ownBalanced_top (st : Structure) (sk pkSeed : List UInt8) (bc : Loc) :
    (ownBalanced st sk pkSeed bc : IProp GF) ⊢ ownBalanced st sk pkSeed bc ∗
      ∃ (top : GoSlice) (rl : List GoSlice) (root : GoSlice),
        structFieldRef balancedCache go!"top" bc ↦□ top ∗ top ↦*□ rl ∗
        ⌜rl[0]? = some root⌝ ∗ root ↦*□ [array.mk 16 (ofU8
          (BtcLean.Shrincs.fxmssNode sk 0 255 pkSeed true st.Depth'.toNat))] := by
  unfold ownBalanced cachedRows
  iintro ⟨%s, %b, %top, %sub, %q, %nxt, %hd, Hg, #Ht, Hu, Hi, Hn,
    ⟨%rl, %root, #Hrows, %Hroot, #Hr, Htail⟩, Hsub, Hnext⟩
  isplitl
  · iexists s, b, top, sub, q, nxt
    iframe Ht
    iframe Hg Hu Hi Hn Hsub Hnext
    isplitr
    · ipureintro; exact hd
    iexists rl, root
    iframe Hrows Hr; iframe; ipureintro; exact Hroot
  iexists top, rl, root
  iframe Ht Hrows Hr
  ipureintro; exact Hroot

end ShrincsGo
end Perennial
