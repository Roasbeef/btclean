import Shrincs.ParLeaves
import Shrincs.Once
import Shrincs.KeySpec
import Shrincs.TopLayer
import Shrincs.FxmssNode

/-!
  # Generating a prescribed SHRINCS key

  The public API receives a tree. The structure validation step lives in
  `Structure.Tree`, before `GenerateKey`. The default call uses both paths
  with an empty option slice.

  Checked claims:
  * `wpGenerateKey` checks both roots and returns an initialized top layer.
  * `wpGenerateKey_of` supplies the worker, Once and SHA-256 proofs.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo


/-- Go definitions used by the call from GenerateKey to generateKey. -/
structure GenerateCode [GooseExts] [GoGlobalContext] [GoLocalContext]
    [GoSemanticsFunctions] : Prop where
  /-- Options are Go functions over the generated options record. -/
  keyOption_type : KeyOption.TypeAssumptions
  /-- The options record has the generated fields. -/
  keyOptions_type : keyOptions.TypeAssumptions
  /-- The internal function executes its translated body. -/
  generateKey_unfold : FuncUnfold generateKey [] generateKey.impl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [sync.Assumptions]


/-- With a prescribed tree and no options, key generation uses both roots. -/
theorem wpGenerateKey (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (T : TreeCode) (C : KeyCode) (G : GenerateCode) (HP : SliceToNodePtrContract (GF := GF))
    (PL : ParLeavesContract (GF := GF) marshaledSha256) (O : OnceContract (GF := GF))
    (HC : FuncUnfold slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty))
    (seed : GoSlice) (sd : List UInt8) (dq : DFrac) (st : Structure) (hv : validStructure st)
    (eSeed : GoInterface) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗ seed ↦*{dq} ofU8 sd ∗
        globalAddr ErrInvalidSeedSize ↦□ eSeed : IProp GF) }}
      (App (App (App (Val (@! GenerateKey)) (Val #seed)) (Val #(prescribedTree st)))
        (Val #slice.nil))
    {{ (l : Loc) (e : GoInterface), RET (PairV #l #e); seed ↦*{dq} ofU8 sd ∗
        if sd.length ≠ 48 then ⌜l = null ∧ e = eSeed⌝ else
        match BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) with
        | .error _ => False
        | .ok (seckey, pubkey) => ⌜e = interface.nil⌝ ∗
            ∃ (once : sync.Once) (leaves : GoSlice), ⌜once.done'.v' ≠ W32 0⌝ ∗
              l ↦ privateKeyOf seckey pubkey st once leaves ∗
              topCache once leaves (BtcLean.Shrincs.slice sd 0 16) (BtcLean.Shrincs.slice sd 32 48)
                (DFrac.own 1) }} := by
  have K := H.code
  have := K.GenerateKey_unfold; have := K.privateKey_type; have := K.publicKey_type
  have := K.structure_type; have := K.shape_type; have := K.node_type; have := K.hasher_type
  have := T.tree_type; have := T.treeKind_type; have := K.leafSecret_type
  have := C.cache_type; have := C.mode_type
  have := G.keyOption_type; have := G.keyOptions_type; have := G.generateKey_unfold
  wp_start as ⟨#Hstarts, #Hends, Hseed, #Hg1⟩
  ihave %Hsl := ownSlice_len $$ Hseed
  wp_auto
  wp_func_call
  wp_call
  simp only [ModeBoth]
  wp_auto
  ihave IH : iprop("i" ∷ i_ptr ↦ (W64 0 : w64)) $$ [i]
  · iframe
  wp_for IH
  have hlen : sd.length = (sint.Z seed.len).toNat := by simpa [ofU8] using Hsl.1
  by_cases h48 : seed.len = W64 48
  swap
  · simp only [h48, decide_false, Bool.not_false]
    wp_auto
    have hne : sd.length ≠ 48 := fun h => h48 (by
      have h1 : sint.Z seed.len = 48 := by have := Hsl.2; omega
      simp only [sint.Z] at h1
      apply BitVec.eq_of_toInt_eq; rw [h1]; rfl)
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
    iapply HΦ
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  have hsd : sd.length = 48 := by rw [hlen, h48]; rfl
  simp only [h48, _root_.decide_true, Bool.not_true, hsd]
  wp_auto
  ihave %Hw := ownSlice_wf $$ Hseed
  have hcap : (48 : Int) ≤ sint.Z seed.cap := by rw [h48] at Hw; exact Hw.2
  have hb1 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 16) ∧
      sint.Z (W64 16) ≤ sint.Z seed.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 16) = 16 from rfl]; omega⟩
  have hb2 : 0 ≤ sint.Z (W64 16) ∧ sint.Z (W64 16) ≤ sint.Z (W64 32) ∧
      sint.Z (W64 32) ≤ sint.Z seed.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 32) = 32 from rfl]; omega⟩
  have hb3 : 0 ≤ sint.Z (W64 32) ∧ sint.Z (W64 32) ≤ sint.Z (W64 48) ∧
      sint.Z (W64 48) ≤ sint.Z seed.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 48) = 48 from rfl]; omega⟩
  icases (privateKey_fields K T C _ _ _).1 $$ sk with
    ⟨Hsks, Hskp, Hpub, Hst, Hleaf, Hcache, Honce, Hleaves, %Hnn⟩
  icases (publicKey_fields K _ _ _).1 $$ Hpub with ⟨Hpks, Hslr, Hsfr, %Hpn⟩
  have hz : (zeroValDef : node) = array.mk 16 (List.replicate 16 (W8 0)) := rfl
  have hzp : (zeroValDef : PublicKey).pkSeed' = array.mk 16 (List.replicate 16 (W8 0)) := rfl
  have hzl : ((List.replicate 16 (W8 0)) : List w8).length = 16 := by simp
  rw [hz, hzp]
  simp only [hb1, _root_.and_self, ↓reduceIte]
  wp_auto
  wp_apply wpModeSeedBoth K C seed sd dq hsd $$ [Hseed] as Hseed
  · iframe
  simp only [hb2, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl seed sd dq (W64 16) (W64 32) 16 rfl rfl (by omega)
    $$ [Hskp Hseed] as %r2 ⟨Hskp, Hseed⟩
  · iframe
  simp only [hb3, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl seed sd dq (W64 32) (W64 48) 32 rfl rfl (by omega)
    $$ [Hpks Hseed] as %r3 ⟨Hpks, Hseed⟩
  · iframe
  wp_apply wpNewLeafSecret K T C _ _ _ st _ hv $$ [Hsks Hst] as ⟨Hsks, Hst⟩
  · iframe
  simp only [ModeStatelessOnly, ModeStatefulOnly]
  wp_auto
  wp_apply wpNewHasher K H.sha H.generic M _ (BtcLean.Shrincs.slice sd 32 (32 + 16)) _
    $$ [Hpkg Hpks] as %t ⟨Hpks, Hr⟩
  · iframe
  have hl16 : ∀ k, k ≤ 32 → (BtcLean.Shrincs.slice sd k (k + 16)).length = 16 := fun k hk => by
    simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop]; omega
  have hrange : FxmssNodeInRange st (W64 0 : w64).toNat 255 :=
    ⟨by simp, le_rfl, fun _ => by simp, fun _ => by simp⟩
  wp_apply wpFxmssNode H M HP PL T t (BtcLean.Shrincs.slice sd 32 (32 + 16)) _ _ _
    (BtcLean.Shrincs.slice sd 0 16) _ st _ (prescribedTree st) _ (W64 0) (W8 0) hv
    (hl16 0 (by decide)) (hl16 32 le_rfl) hrange rfl (by simp [prescribedTree])
    $$ [Hr Hpks Hleaf Hst] as ⟨Hr, Hpks, Hleaf, Hst⟩
  · iframe; iframe Hstarts Hends
  wp_auto
  wp_apply wpTopLayerLeaves H HP PL O sk_ptr (BtcLean.Shrincs.slice sd 0 16)
    (BtcLean.Shrincs.slice sd 32 (32 + 16)) (DFrac.own 1) zeroValDef slice.nil
    (hl16 0 (by decide)) (hl16 32 le_rfl) $$ [Hsks Hpks Honce Hleaves]
    as %xs %done ⟨Hsks, Hpks, Honce, Hleaves, %hd, Hxs⟩
  · iframe; iframe Hstarts Hends
    unfold topCache
    ileft; ipureintro; exact ⟨rfl, rfl, rfl⟩
  wp_apply wpSlRoot H M HC _ (BtcLean.Shrincs.slice sd 32 (32 + 16))
    (BtcLean.Shrincs.slice sd 0 16) _ xs _ $$ [Hpks Hxs] as ⟨Hpks, Hxs⟩
  · iframe
  obtain ⟨seckey, pubkey, hk, hpriv⟩ := shrincsKeygen_valid sd hsd st hv
  simp only [hk, ne_eq, not_true_eq_false, ↓reduceIte, Nat.reduceAdd]
  have hp := publicKey_fields (GF := GF) K (structFieldRef PrivateKey go!"pub" sk_ptr)
    (publicKeyOf (BtcLean.Shrincs.slice sd 32 48)
      (BtcLean.Shrincs.xmssNode (BtcLean.Shrincs.slice sd 0 16) 0 9
        (BtcLean.Shrincs.slice sd 32 48) 4 0)
      (BtcLean.Shrincs.fxmssNode (BtcLean.Shrincs.slice sd 0 16) 0 255
        (BtcLean.Shrincs.slice sd 32 48) (decide (st.Shape' = W8 1)) st.Depth'.toNat))
    (DFrac.own 1)
  simp only [publicKeyOf] at hp
  ihave Hpub := hp.2 $$ [Hpks Hslr Hsfr]
  · iframe; ipureintro; exact Hpn
  have hq := privateKey_fields (GF := GF) K T C sk_ptr
    (privateKeyOf seckey pubkey st done xs) (DFrac.own 1)
  rw [hpriv] at hq
  simp only [privateKeyMk] at hq
  ihave Hsk := hq.2 $$ [Hsks Hskp Hpub Hst Hleaf Hcache Honce Hleaves]
  · iframe; ipureintro; exact Hnn
  iapply HΦ
  iframe
  isplitr
  · ipureintro; rfl
  iexists done, xs
  isplitr
  · ipureintro; exact hd
  rw [hpriv]
  iframe
  unfold topCache
  iright
  iframe
  ipureintro; exact hd

/-- Public key generation with the SHA-256 marshaling lemmas discharged. -/
theorem wpGenerateKey_of (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (M : Sha256MarshalCode)
    (T : TreeCode) (C : KeyCode) (G : GenerateCode) (HP : SliceToNodePtrContract (GF := GF))
    (MP : MaxProcsContract (GF := GF))
    (HC : FuncUnfold slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty))
    (seed : GoSlice) (sd : List UInt8) (dq : DFrac) (st : Structure) (hv : validStructure st)
    (eSeed : GoInterface) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗ seed ↦*{dq} ofU8 sd ∗
        globalAddr ErrInvalidSeedSize ↦□ eSeed : IProp GF) }}
      (App (App (App (Val (@! GenerateKey)) (Val #seed)) (Val #(prescribedTree st)))
        (Val #slice.nil))
    {{ (l : Loc) (e : GoInterface), RET (PairV #l #e); seed ↦*{dq} ofU8 sd ∗
        if sd.length ≠ 48 then ⌜l = null ∧ e = eSeed⌝ else
        match BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) with
        | .error _ => False
        | .ok (seckey, pubkey) => ⌜e = interface.nil⌝ ∗
            ∃ (once : sync.Once) (leaves : GoSlice), ⌜once.done'.v' ≠ W32 0⌝ ∗
              l ↦ privateKeyOf seckey pubkey st once leaves ∗
              topCache once leaves (BtcLean.Shrincs.slice sd 0 16) (BtcLean.Shrincs.slice sd 32 48)
                (DFrac.own 1) }} := by
  have H : HasherHyps (GF := GF) marshaledSha256 :=
    ⟨K, KS, E, hR, unmarshalContract_of M KS, appendContract_of M KS⟩
  exact wpGenerateKey H M T C G HP (wpParLeaves H M MP) wpOnce HC seed sd dq st hv eSeed

end
end ShrincsGo
end Perennial
