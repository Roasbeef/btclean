import Shrincs.BalancedCacheRep

/-!
  # Building a replacement bottom subtree

  The signer can rebuild a bottom subtree synchronously or send the result
  to a channel. Both paths access only the immutable cache fields.

  Checked claims:
  * `wpBalancedBuildSub` produces the rows for the requested subtree index.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- Rebuilding a bottom subtree returns its complete set of rows and requires
only shared access to the seed, leaf secret and immutable cache fields. -/
theorem wpBalancedBuildSub (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (C : CacheCode) (pkSeed : List UInt8) (pk ls : Loc) (sk : List UInt8) (st : Structure)
    (bc : Loc) (split bottom : w8) (i : w64) (hs : st.Shape' = W8 1)
    (hd : split.toNat + bottom.toNat = st.Depth'.toNat) (hD : st.Depth'.toNat ≤ 32)
    (hi : i.toNat < 2 ^ split.toNat) (hsk : sk.length = 16) (hpk : pkSeed.length = 16) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
        pk ↦□ (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦□ leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        balancedGeometry st bc split bottom : IProp GF) }}
      (App (App (App (Val (bc @!! go.GoType.PointerType balancedCache.ty @!! go!"buildSub"))
        (Val #pk)) (Val #ls)) (Val #i))
    {{ (rows : GoSlice), RET #rows; cachedRows st sk pkSeed i.toNat split.toNat bottom.toNat rows }}
    := by
  have K := H.code
  have := K.node_type; have := K.leafSecret_type; have := C.balancedCache_type
  unfold balancedGeometry
  iintro %Φ ⟨#Hpkg, #Hstart, #Hend, #Hpk, #Hls, #Hi, #Hd, #Hl, #Hsplit, #Hbottom⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  have shift (x : w64) : W64 0 <<< x = W64 0 := by
    rw [BitVec.shiftLeft_eq']; simp
  have add (x : w8) : W8 0 + x = x := BitVec.zero_add x
  have bor (x : w64) : W64 0 ||| x = x := BitVec.zero_or
  rw [shift, add, add, bor]
  iapply wp_fupd
  wp_apply wpFxmssSubtreeRows H M HP PL pkSeed pk DFrac.discard ls sk DFrac.discard st i split
    hs (by omega) hD hi hsk hpk $$ [] as %rows ⟨-, -, %rl, %root, Hrows, %Hroot, Hr, Htail⟩
  · iframe Hstart Hend Hpk Hls
  imod ownSlice_persist $$ Hrows with #Hrows
  imod ownSlice_persist $$ Hr with #Hr
  rw [show st.Depth'.toNat - split.toNat = bottom.toNat by omega]
  imodintro
  iapply HΦ
  unfold cachedRows
  iexists rl, root
  iframe Hrows Hr; iframe; ipureintro; exact Hroot

end ShrincsGo
end Perennial
