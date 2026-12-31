import Shrincs.SignStateful
import Shrincs.NodeCacheAuthPath

/-!
  # Stateful signing with an installed cache

  The signer reads the immutable key fields and owns the node cache while
  computing the authentication path. Background subtree builds can retain
  read access to the seeds.

  Checked claims:
  - `wpSignStatefulCached` gives the specification's signature or grind error.
  - `wpSignStatefulCached_res` names the specification result for callers.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [sync.Assumptions]

/-- Signing at a prescribed leaf with an installed node cache returns the
specified stateful signature or the grind error, preserving the cache. -/
theorem wpSignStatefulCached (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (T : TreeCode) (C : KeyCode) (CC : CacheCode)
    (P : PrfMsgCode) (HM : HmacCode)
    (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (cache : Loc) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (once : sync.Once) (leaves : GoSlice) (dt : DFrac)
    (hss : skSeed.length = 16) (hsl : slRoot.length = 16) (hpk : pkSeed.length = 16)
    (index : w64) (height : w8) (eG : GoInterface) (heG : eG ≠ interface.nil)
    (hv : validStructure st)
    (hin : FxmssNodeInRange st index.toNat height.toNat)
    (hbal : st.Shape' = W8 1 → 255 - height.toNat = st.Depth'.toNat) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
        msg ↦*□ ofU8 m ∗ ctx ↦*□ ofU8 c ∗
        signingRep sk { privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves with
          cache' := cache } DFrac.discard dt ∗ ownCache st skSeed pkSeed cache ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"signStateful"))
        (Val #msg)) (Val #ctx)) (Val #(⟨index, W8 255 - height⟩ : Leaf)))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        msg ↦*□ ofU8 m ∗ ctx ↦*□ ofU8 c ∗
        signingRep sk { privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves with
          cache' := cache } DFrac.discard dt ∗ ownCache st skSeed pkSeed cache ∗
        match statefulSign m c skSeed skPrf pkSeed slRoot sfRoot (decide (st.Shape' = W8 1))
            st.Depth'.toNat index.toNat height.toNat with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 x ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ }} := by
  have step := wpSignStatefulWithPath H M HP PL T C P HM hoff msg ctx m c DFrac.discard
    DFrac.valid_discard sk skSeed skPrf pkSeed slRoot sfRoot st once leaves hss hsl hpk
    index height eG heG hv hin dt cache (ownCache (GF := GF) st skSeed pkSeed cache)
  have done := step (by
    intro _ sig bs pk ls tp
    have hd : (W8 255 - height).toNat = 255 - height.toNat := by
      rw [BitVec.toNat_sub, show (W8 255 : w8).toNat = 255 from rfl]
      have := height.isLt; omega
    have hback : 255 - (W8 255 - height).toNat = height.toNat := by
      rw [hd]; have := height.isLt; omega
    have hi : FxmssNodeInRange st index.toNat (255 - (W8 255 - height).toNat) := by
      rwa [hback]
    iintro %Φ ⟨#Hpkg, #Hstarts, #Hends, Hs, Hcap, #Hpk, #Hls, #Htr, Hcache⟩ HΦ
    wp_apply wpNodeCacheAuthPath H M HP PL T CC cache pkSeed sig bs pk ls skSeed tp st
      ⟨index, W8 255 - height⟩ hv hss hpk hi (fun h => BitVec.eq_of_toNat_eq (hd.trans (hbal h)))
      $$ [Hs Hcap Hcache] as %out ⟨Hcache, Hs, Hcap⟩
    · iframe Hstarts Hends Hpk Hls Htr; iframe
    iapply HΦ
    iframe Hpk Hls Htr; iframe)
  iintro %Φ HPs HΦ
  iapply done $$ HPs
  iexact HΦ

/-- `wpSignStatefulCached` with the spec's result named `res`, so that callers can
case on it before applying the triple. -/
theorem wpSignStatefulCached_res (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (T : TreeCode) (C : KeyCode) (CC : CacheCode)
    (P : PrfMsgCode) (HM : HmacCode)
    (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (cache : Loc) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (once : sync.Once) (leaves : GoSlice) (dt : DFrac)
    (hss : skSeed.length = 16) (hsl : slRoot.length = 16) (hpk : pkSeed.length = 16)
    (index : w64) (height : w8) (eG : GoInterface) (heG : eG ≠ interface.nil)
    (hv : validStructure st)
    (hin : FxmssNodeInRange st index.toNat height.toNat)
    (hbal : st.Shape' = W8 1 → 255 - height.toNat = st.Depth'.toNat)
    (res : Except BtcLean.Shrincs.ShrincsError (List UInt8))
    (hres : statefulSign m c skSeed skPrf pkSeed slRoot sfRoot (decide (st.Shape' = W8 1))
      st.Depth'.toNat index.toNat height.toNat = res) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
        msg ↦*□ ofU8 m ∗ ctx ↦*□ ofU8 c ∗
        signingRep sk { privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves with
          cache' := cache } DFrac.discard dt ∗ ownCache st skSeed pkSeed cache ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"signStateful"))
        (Val #msg)) (Val #ctx)) (Val #(⟨index, W8 255 - height⟩ : Leaf)))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        msg ↦*□ ofU8 m ∗ ctx ↦*□ ofU8 c ∗
        signingRep sk { privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves with
          cache' := cache } DFrac.discard dt ∗ ownCache st skSeed pkSeed cache ∗
        match res with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 x ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ }} := by
  have := wpSignStatefulCached H M HP PL T C CC P HM hoff msg ctx m c cache sk skSeed
    skPrf pkSeed slRoot sfRoot st once leaves dt hss hsl hpk index height eG heG hv hin hbal
  rw [hres] at this
  exact this

end
end ShrincsGo
end Perennial
