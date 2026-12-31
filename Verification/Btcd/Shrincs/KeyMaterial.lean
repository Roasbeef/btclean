import Shrincs.TreeConstructors
import Shrincs.VerifyStateless

/-!
  # Secret material for prescribed layouts

  The serialized structure is not a field of the new private key. The
  key holds the tree and the seed paired with its structure. A prescribed
  tree uses the ordinary seed, without the custom-layout derivation.

  Checked claims:
  * `wpNewLeafSecret` returns the original seed and structure.
  * `privateKey_fields` splits ownership of all eight private-key fields.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

/-- The generated code needed to assemble a key and read its fields. -/
structure KeyCode [GooseExts] [GoGlobalContext] [GoLocalContext]
    [GoSemanticsFunctions] : Prop where
  /-- The cache pointer has the translated Go type. -/
  cache_type : nodeCache.TypeAssumptions
  /-- The leaf secret constructor executes its Go body. -/
  newLeafSecret_unfold : FuncUnfold newLeafSecret [] newLeafSecret.impl
  /-- The derivation mode has the translated Go type. -/
  mode_type : Mode.TypeAssumptions
  /-- The mode-specific seed function executes its Go body. -/
  modeSeed_unfold : FuncUnfold modeSeed [] modeSeed.impl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- For a prescribed tree, `newLeafSecret` pairs the seed with the tree's
two structure bytes and preserves both inputs. -/
theorem wpNewLeafSecret (K : ShrincsCode) (T : TreeCode) (C : KeyCode)
    (p q : Loc) (seed : node) (st : Structure) (dq : DFrac) (hv : validStructure st) :
    {{ (p ↦{dq} seed ∗ q ↦{dq} prescribedTree st : IProp GF) }}
      (App (App (Val (@! newLeafSecret)) (Val #p)) (Val #q))
    {{ RET #(leafSecret.mk seed st); p ↦{dq} seed ∗ q ↦{dq} prescribedTree st }} := by
  have := K.structure_type; have := K.shape_type; have := K.leafSecret_type
  have := K.node_type; have := T.tree_type; have := T.treeKind_type
  have := C.newLeafSecret_unfold
  wp_start as ⟨Hs, Ht⟩
  wp_auto
  wp_apply wpTreeStructurePtr K T q (prescribedTree st) dq (prescribed_ne_join hv) $$ [Ht] as Ht
  · iframe
  icases (tree_fields T _ _ _).1 $$ Ht with ⟨Hk, Hd, Hz, Hlast, Hl, Hr, %Hnn⟩
  wp_auto
  have hk : st.Shape' ≠ W8 2 := prescribed_ne_join hv
  simp only [hk, decide_false, Bool.not_false]
  wp_auto
  iapply HΦ
  iframe
  iapply (tree_fields T _ _ _).2
  iframe
  ipureintro; exact Hnn


/-- A private key's points-to is its eight fields' points-tos. -/
theorem privateKey_fields (K : ShrincsCode) (T : TreeCode) (C : KeyCode)
    (l : Loc) (v : PrivateKey) (dq : DFrac) :
    (l ↦{dq} v : IProp GF) ⊣⊢
      (structFieldRef PrivateKey go!"skSeed" l ↦{dq} v.skSeed' ∗
        structFieldRef PrivateKey go!"skPRF" l ↦{dq} v.skPRF' ∗
        structFieldRef PrivateKey go!"pub" l ↦{dq} v.pub' ∗
        structFieldRef PrivateKey go!"tree" l ↦{dq} v.tree' ∗
        structFieldRef PrivateKey go!"leaf" l ↦{dq} v.leaf' ∗
        structFieldRef PrivateKey go!"cache" l ↦{dq} v.cache' ∗
        structFieldRef PrivateKey go!"topOnce" l ↦{dq} v.topOnce' ∗
        structFieldRef PrivateKey go!"topLeaves" l ↦{dq} v.topLeaves' ∗ ⌜l ≠ null⌝) := by
  have := K.node_type; have := K.publicKey_type; have := K.privateKey_type
  have := K.structure_type; have := K.shape_type
  have := T.tree_type; have := T.treeKind_type; have := C.cache_type; have := K.leafSecret_type
  rw [typedPointsto_unseal_eq]
  simp only [typedPointstoDef]
  constructor
  · iintro ⟨⟨Ha, Hb, Hc, Hd, He, Hf, Hg, Hh, -⟩, %Hn⟩
    iframe
    ipureintro; exact Hn
  · iintro ⟨Ha, Hb, Hc, Hd, He, Hf, Hg, Hh, %Hn⟩
    isplitl
    · iframe
    · ipureintro; exact Hn

/-- The Go private key whose fields hold `skSeed`, `skPrf`, the public key
`(pkSeed, slRoot, sfRoot)` the prescribed tree and the top-layer cache. -/
noncomputable def privateKeyMk (skSeed skPrf pkSeed slRoot sfRoot : List UInt8)
    (st : Structure) (once : sync.Once) (leaves : GoSlice) : PrivateKey :=
  PrivateKey.mk (array.mk 16 (ofU8 skSeed)) (array.mk 16 (ofU8 skPrf))
    (publicKeyOf pkSeed slRoot sfRoot) (prescribedTree st)
    (leafSecret.mk (array.mk 16 (ofU8 skSeed)) st) null once leaves

/-- The auxiliary randomness pointer `ap` that `signStateless` takes: nil for
`none`, and a non-nil pointer to a 16-byte array holding `a` for `some a`. -/
noncomputable def auxRep (ap : Loc) (aux : Option (List UInt8)) (da : DFrac) : IProp GF :=
  iprop(⌜ap = null ∧ aux = none⌝ ∨ ∃ a, ⌜ap ≠ null ∧ aux = some a ∧ a.length = 16⌝ ∗
    ap ↦{da} (array.mk 16 (ofU8 a) : GoArray w8 16))

/-- The auxiliary randomness pointer is nil with no randomness, or a non-nil
pointer to the 16 bytes of `a` with randomness `some a`. -/
theorem auxRep_eq (ap : Loc) (aux : Option (List UInt8)) (da : DFrac) :
    auxRep (GF := GF) ap aux da ⊣⊢ iprop(⌜ap = null ∧ aux = none⌝ ∨ ∃ a,
      ⌜ap ≠ null ∧ aux = some a ∧ a.length = 16⌝ ∗
        ap ↦{da} (array.mk 16 (ofU8 a) : GoArray w8 16)) := .rfl

/-- `copy(a[:], seed[lo:hi])` into a 16-byte array `a`, for a seed slice
holding `sd` and a window `[k, k + 16)` of it, stores bytes `k` to `k + 16` of
`sd` in `a` and gives the seed back. -/
theorem wpCopySeedWindow (l : Loc) (B : List w8) (hB : B.length = 16) (seed : GoSlice)
    (sd : List UInt8) (dq : DFrac) (lo hi : w64) (k : Nat) (hlo : sint.Z lo = k)
    (hhi : sint.Z hi = k + 16) (hk : k + 16 ≤ sd.length) :
    {{ (l ↦ (array.mk 16 B : GoArray w8 16) ∗ seed ↦*{dq} ofU8 sd : IProp GF) }}
      (App (App (Val #(functions go.copy [go.byte.SliceType]))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (W64 16 - W64 0)
          (W64 16 - W64 0))))
        (Val #(slice.slice seed w8 lo hi)))
    {{ (r : w64), RET #r; l ↦ (array.mk 16 (ofU8 (BtcLean.Shrincs.slice sd k (k + 16))) :
          GoArray w8 16) ∗ seed ↦*{dq} ofU8 sd }} := by
  iintro %Φ ⟨Hl, Hs⟩ HΦ
  ihave %Hsl := ownSlice_len $$ Hs
  have hsd : (ofU8 sd).length = sd.length := by simp [ofU8]
  have hlen : sd.length = (sint.Z seed.len).toNat := by simpa [ofU8] using Hsl.1
  have hlen0 := Hsl.2
  have hsplit := ownSlice_slice (GF := GF) (V := w8) lo hi seed dq (ofU8 sd)
    ⟨by omega, by omega, by omega⟩
  rw [show sint.nat lo = k by simp only [sint.nat, hlo]; omega,
    show sint.nat hi = k + 16 by simp only [sint.nat, hhi]; omega, subslice_ofU8] at hsplit
  icases hsplit.1 $$ Hs with ⟨H1, H2, H3⟩
  have wl := array_window (V := w8) (GF := GF) l 16 0 16 B (DFrac.own 1) (by omega) le_rfl
    (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wl
  rw [show sint.Z (W64 0) = 0 from rfl]
  icases wl $$ Hl with ⟨Hls, Hlw⟩
  wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hls H2] as %r ⟨%Hr, Hls, H2⟩
  · iframe
  have hw : (ofU8 (BtcLean.Shrincs.slice sd k (k + 16))).length = 16 := by
    simp only [ofU8, List.length_map, BtcLean.Shrincs.slice_length hk]; omega
  have hB16 : (B.take 16).length = 16 := by simp [hB]
  rw [hB16, List.take_of_length_le (l := ofU8 (BtcLean.Shrincs.slice sd k (k + 16))) (by omega),
    List.drop_of_length_le (l := B.take 16) (by omega), List.append_nil]
  ihave Hl := Hlw $$ %_ %hw Hls
  ihave Hs := hsplit.2 $$ [H1 H2 H3]
  · iframe
  rw [List.drop_of_length_le (l := B) (by omega), List.append_nil]
  iapply HΦ
  iframe

/-- In both-path mode, Go copies the first seed window verbatim. -/
theorem wpModeSeedBoth (K : ShrincsCode) (C : KeyCode) (seed : GoSlice)
    (sd : List UInt8) (dq : DFrac) (hs : sd.length = 48) :
    {{ (seed ↦*{dq} ofU8 sd : IProp GF) }}
      (App (App (Val (@! modeSeed)) (Val #(slice.slice seed w8 (W64 0) (W64 16))))
        (Val #(W8 0)))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.slice sd 0 16)) : node);
        seed ↦*{dq} ofU8 sd }} := by
  have := K.node_type
  have := C.mode_type
  have := C.modeSeed_unfold
  wp_start as Hseed
  wp_auto
  wp_apply wpCopySeedWindow skSeed_ptr (List.replicate 16 (W8 0)) (by simp)
    seed sd dq (W64 0) (W64 16) 0 rfl rfl (by omega) $$ [skSeed Hseed] as %r ⟨skSeed, Hseed⟩
  · iframe
  iapply HΦ
  iframe

end
end ShrincsGo
end Perennial
