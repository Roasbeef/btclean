import Shrincs.WotsKeygen

/-!
  # XMSS and FXMSS node computation

  `xmssNode(skSeed, index, height, layer, tree)` and
  `fxmssNode(skSeed, index, height, s)` compute a tree node by recursion: a
  leaf is a WOTS public key, and an inner node is `h2` of its two children
  under the node's tree address. This module proves they return the spec's
  `xmssNode` and `fxmssNode`, by induction on the height.

  Go doubles the index with `index << 1` and `index << 1 + 1` in `uint32`
  (XMSS) and `uint64` (FXMSS). Those wrap unless the subtree's leaves fit
  the word, so each triple carries a range precondition that the recursion
  keeps:
  - XMSS: `(index + 1) * 2 ^ height ≤ 2 ^ 32`. Key generation calls it with
    index 0 and height 9.
  - FXMSS: `FxmssNodeInRange`, which bounds the node's depth by the tree
    depth and, for a balanced tree, the index by `2 ^ depth`; with a balanced
    depth of at most 64, the doubled index fits in `uint64`. The balanced
    trees that btcd accepts have depth at most 32. Key generation calls
    it with index 0 and height 255.

  Checked claims:
  - `wpXmssNode`: the result is `xmssNode sk index height pkSeed layer tree`.
  - `wpFxmssNode`: the result is `fxmssNode sk index height pkSeed
    (shape = 1) depth`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- Go's `uint32` shift `x << 1` is `2 * x` when that is below `2 ^ 32`. -/
theorem shl1_u32 (x : w32) (h : 2 * x.toNat < 2 ^ 32) : (x <<< W64 1 : w32).toNat = 2 * x.toNat := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
  simp only [show (W64 1 : w64).toNat = 1 from rfl, Nat.shiftLeft_eq]
  omega

/-- Go's `uint32` expression `x << 1 + 1` is `2 * x + 1` when that is below
`2 ^ 32`. -/
theorem shl1_add1_u32 (x : w32) (h : 2 * x.toNat + 1 < 2 ^ 32) :
    (x <<< W64 1 + W32 1 : w32).toNat = 2 * x.toNat + 1 := by
  rw [BitVec.toNat_add, shl1_u32 x (by omega), show (W32 1 : w32).toNat = 1 from rfl]
  omega

/-- Go's `uint64` shift `x << 1` is `2 * x` when that is below `2 ^ 64`. -/
theorem shl1_u64 (x : w64) (h : 2 * x.toNat < 2 ^ 64) : (x <<< W64 1 : w64).toNat = 2 * x.toNat := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
  simp only [show (W64 1 : w64).toNat = 1 from rfl, Nat.shiftLeft_eq]
  omega

/-- Go's `uint64` expression `x << 1 + 1` is `2 * x + 1` when that is below
`2 ^ 64`. -/
theorem shl1_add1_u64 (x : w64) (h : 2 * x.toNat + 1 < 2 ^ 64) :
    (x <<< W64 1 + W64 1 : w64).toNat = 2 * x.toNat + 1 := by
  rw [BitVec.toNat_add, shl1_u64 x (by omega), show (W64 1 : w64).toNat = 1 from rfl]
  omega

/-- Go's `uint8` comparison `255 - height == depth` is the natural-number
comparison. -/
theorem depth_eq_u8 (height depth : w8) :
    (W8 255 - height = depth) ↔ 255 - height.toNat = depth.toNat := by
  have e := W8_sub 255 height (by norm_num) (by have := height.isLt; omega)
  simp only [Nat.cast_ofNat] at e
  rw [← e]
  constructor
  · intro h; rw [← h]; simp only [W8, BitVec.toNat_ofInt]; have := height.isLt; omega
  · intro h; apply BitVec.eq_of_toNat_eq
    simp only [W8, BitVec.toNat_ofInt]; have := height.isLt; omega

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- For a hasher keyed to `pkSeed`, a 16-byte secret seed `sk`, and a node
whose subtree's leaf indices `index * 2 ^ height` to
`(index + 1) * 2 ^ height - 1` fit in `uint32`,
`t.xmssNode(skSeed, index, height, layer, tree)` returns the spec's
`xmssNode sk index height pkSeed layer tree` and gives the hasher and the seed
back. -/
theorem wpXmssNode (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics) (t : Loc)
    (pkSeed : List UInt8) (skSeed : Loc) (sk : List UInt8) (dk : DFrac)
    (layer : w8) (tree : w64) (hsk : sk.length = 16) (n : Nat) :
    ∀ (index height : w32), height.toNat = n → (index.toNat + 1) * 2 ^ n ≤ 2 ^ 32 →
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"xmssNode"))
        (Val #skSeed)) (Val #index)) (Val #height)) (Val #layer)) (Val #tree))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.xmssNode sk index.toNat height.toNat pkSeed
          layer.toNat tree.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  induction n with
  | zero =>
    intro index height hh hi
    obtain rfl : height = W32 0 := BitVec.eq_of_toNat_eq hh
    iintro %Φ ⟨#Hpkg, Hr, Hsk⟩ HΦ
    wp_method_call
    wp_call
    wp_auto
    wp_apply wpWotsTWPubKey marshaled H HS t pkSeed skSeed sk dk layer tree index hsk
      $$ [Hr Hsk] as ⟨Hr, Hsk⟩
    · iframe
    rw [show (W32 0 : w32).toNat = 0 from rfl]
    simp only [BtcLean.Shrincs.xmssNode]
    iapply HΦ
    iframe
  | succ n ih =>
    intro index height hh hi
    have hne : height ≠ W32 0 := fun h => by subst h; simp at hh
    iintro %Φ ⟨#Hpkg, Hr, Hsk⟩ HΦ
    wp_method_call
    wp_call
    wp_auto
    simp only [hne, decide_false]
    wp_auto
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hi2 : (2 * index.toNat + 2) * 2 ^ n ≤ 2 ^ 32 := by
      rw [pow_succ] at hi; nlinarith
    have hlt : 2 * index.toNat + 1 < 2 ^ 32 := by nlinarith
    have hsub : (height - W32 1).toNat = n := by
      rw [BitVec.toNat_sub, show (W32 1 : w32).toNat = 1 from rfl]; omega
    have hl := shl1_u32 index (by omega)
    have hr := shl1_add1_u32 index hlt
    wp_apply ih (index <<< W64 1) (height - W32 1) hsub (by rw [hl]; nlinarith)
      $$ [Hr Hsk] as ⟨Hr, Hsk⟩
    · iframe
    wp_apply ih (index <<< W64 1 + W32 1) (height - W32 1) hsub (by rw [hr]; nlinarith)
      $$ [Hr Hsk] as ⟨Hr, Hsk⟩
    · iframe
    wp_apply wpXmssTreeAddr K layer tree height index
    wp_apply wpH2Rep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) left_ptr right_ptr _ _
      (DFrac.own 1) (DFrac.own 1) (BtcLean.Shrincs.xmssNode_length ..)
      (BtcLean.Shrincs.xmssNode_length ..) $$ [Hr adrs left right] as ⟨Hr, Ha, Hl, Hrt⟩
    · iframe
    rw [hl, hr, hsub, hh]
    have hspec : BtcLean.Shrincs.xmssNode sk index.toNat (n + 1) pkSeed layer.toNat tree.toNat =
        BtcLean.Shrincs.hashH pkSeed (.xmssTree layer.toNat tree.toNat (n + 1) index.toNat)
          (BtcLean.Shrincs.xmssNode sk (2 * index.toNat) n pkSeed layer.toNat tree.toNat ++
            BtcLean.Shrincs.xmssNode sk (2 * index.toNat + 1) n pkSeed layer.toNat tree.toNat) := by
      simp only [BtcLean.Shrincs.xmssNode, Nat.shiftLeft_eq, pow_one, Nat.mul_comm]
    rw [hspec]
    iapply HΦ
    iframe

/-- The bound on an FXMSS node `(index, height)` that `fxmssNode` keeps while
it recurses: the node's depth `255 - height` is at most the tree depth, a
balanced tree's index is below `2 ^ depth`, and an unbalanced tree's index
is 0 or 1. -/
def FxmssNodeInRange (st : Structure) (index : Nat) (height : Nat) : Prop :=
  255 - height ≤ st.Depth'.toNat ∧ height ≤ 255 ∧
    (st.Shape' = W8 1 → index < 2 ^ (255 - height)) ∧ (st.Shape' ≠ W8 1 → index ≤ 1)

/-- For a hasher keyed to `pkSeed`, a 16-byte secret seed `sk`, a structure
whose balanced depth is at most 64, and a node `(index, height)` in the range
`FxmssNodeInRange`, `t.fxmssNode(skSeed, index, height, s)` returns the spec's
`fxmssNode sk index height pkSeed (shape = 1) depth` and gives the hasher and
the seed back. -/
theorem wpFxmssNode (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics) (t : Loc)
    (pkSeed : List UInt8) (skSeed : Loc) (sk : List UInt8) (dk : DFrac)
    (st : Structure) (hbal : st.Shape' = W8 1 → st.Depth'.toNat ≤ 64) (hsk : sk.length = 16)
    (n : Nat) :
    ∀ (index : w64) (height : w8), height.toNat = n →
    FxmssNodeInRange st index.toNat n →
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"fxmssNode"))
        (Val #skSeed)) (Val #index)) (Val #height)) (Val #st))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk index.toNat height.toNat pkSeed
          (decide (st.Shape' = W8 1)) st.Depth'.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := K.structure_type; have := K.shape_type
  induction n with
  | zero =>
    intro index height hh hi
    obtain rfl : height = W8 0 := BitVec.eq_of_toNat_eq hh
    have hd : W8 255 - W8 0 = st.Depth' := by
      rw [depth_eq_u8]; have := st.Depth'.isLt; have := hi.1; simp at this ⊢; omega
    iintro %Φ ⟨#Hpkg, Hr, Hsk⟩ HΦ
    wp_method_call
    wp_call
    wp_auto
    simp only [hd, _root_.decide_true]
    wp_auto
    wp_apply wpWotsCPubKey marshaled H HS t pkSeed skSeed sk dk (W8 0) index st hsk
      $$ [Hr Hsk] as ⟨Hr, Hsk⟩
    · iframe
    simp only [show (W8 0 : w8).toNat = 0 from rfl, BtcLean.Shrincs.fxmssNode]
    iapply HΦ
    iframe
  | succ n ih =>
    intro index height hh hi
    obtain ⟨hi1, hi2, hi3, hi4⟩ := hi
    have hspecleaf :
        (255 - (n + 1) = st.Depth'.toNat ∨ (!decide (st.Shape' = W8 1) ∧ index.toNat = 1)) →
        BtcLean.Shrincs.fxmssNode sk index.toNat (n + 1) pkSeed (decide (st.Shape' = W8 1))
          st.Depth'.toNat = BtcLean.Shrincs.wotsCPubkeyGen sk pkSeed (n + 1) index.toNat
          (decide (st.Shape' = W8 1)) st.Depth'.toNat := by
      intro h
      have h' : BtcLean.Shrincs.fxmssHeight - (n + 1) = st.Depth'.toNat ∨
          (!decide (st.Shape' = W8 1) ∧ index.toNat = 1) := h
      simp only [BtcLean.Shrincs.fxmssNode, h', ↓reduceIte]
    rw [hh]
    iintro %Φ ⟨#Hpkg, Hr, Hsk⟩ HΦ
    wp_method_call
    wp_call
    wp_auto
    by_cases hd : 255 - (n + 1) = st.Depth'.toNat
    · have hd' : W8 255 - height = st.Depth' := (depth_eq_u8 _ _).mpr (by omega)
      simp only [hd', _root_.decide_true]
      wp_auto
      wp_apply wpWotsCPubKey marshaled H HS t pkSeed skSeed sk dk height index st hsk
        $$ [Hr Hsk] as ⟨Hr, Hsk⟩
      · iframe
      rw [hh, hspecleaf (.inl hd)]
      iapply HΦ
      iframe
    have hd' : ¬ W8 255 - height = st.Depth' := fun h => hd (by rw [depth_eq_u8] at h; omega)
    simp only [hd', decide_false]
    wp_auto
    wp_apply wpBalancedPtr K s_ptr st _ $$ [s] as s
    · iframe
    by_cases hleaf : st.Shape' ≠ W8 1 ∧ index.toNat = 1
    · have hix : index = W64 1 := BitVec.eq_of_toNat_eq (by rw [hleaf.2]; rfl)
      have hdf : decide (st.Shape' = W8 1) = false := decide_eq_false hleaf.1
      rw [hspecleaf (.inr ⟨by simp only [hdf, Bool.not_false], hleaf.2⟩)]
      simp only [hdf, Bool.not_false]
      wp_auto
      simp only [hix, _root_.decide_true]
      wp_auto
      wp_apply wpWotsCPubKey marshaled H HS t pkSeed skSeed sk dk height (W64 1) st hsk
        $$ [Hr Hsk] as ⟨Hr, Hsk⟩
      · iframe
      simp only [hh, hdf, show (W64 1 : w64).toNat = 1 from rfl]
      iapply HΦ
      iframe
    have hlt : 255 - (n + 1) < st.Depth'.toNat := by omega
    have hc1 : 2 * index.toNat + 1 < 2 ^ 64 ∧ FxmssNodeInRange st (2 * index.toNat) n ∧
        FxmssNodeInRange st (2 * index.toNat + 1) n := by
      by_cases hb : st.Shape' = W8 1
      · have h1 := hi3 hb
        have h2 := hbal hb
        have e : 255 - n = (255 - (n + 1)) + 1 := by omega
        have h3 : 2 ^ (255 - n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have e2 : 2 ^ (255 - n) = 2 ^ (255 - (n + 1)) * 2 := by rw [e, pow_succ]
        refine ⟨by omega, ⟨by omega, by omega, fun _ => by omega, fun h => absurd hb h⟩,
          ⟨by omega, by omega, fun _ => by omega, fun h => absurd hb h⟩⟩
      · have h0 : index.toNat = 0 := by
          have := hi4 hb; have : ¬ index.toNat = 1 := fun h => hleaf ⟨hb, h⟩; omega
        rw [h0]
        refine ⟨by norm_num, ⟨by omega, by omega, fun h => absurd h hb, fun _ => by omega⟩,
          ⟨by omega, by omega, fun h => absurd h hb, fun _ => by omega⟩⟩
    obtain ⟨hc1, hR0, hR1⟩ := hc1
    have hcase : st.Shape' = W8 1 ∨ (st.Shape' ≠ W8 1 ∧ index ≠ W64 1) := by
      by_cases hb : st.Shape' = W8 1
      · exact .inl hb
      · exact .inr ⟨hb, fun h => hleaf ⟨hb, by rw [h]; rfl⟩⟩
    have hnot : ¬ (255 - (n + 1) = st.Depth'.toNat ∨
        (!decide (st.Shape' = W8 1) ∧ index.toNat = 1)) := by
      rintro (h | ⟨h1, h2⟩)
      · omega
      · exact hleaf ⟨fun h => by simp [h] at h1, h2⟩
    have hnot' : ¬ (BtcLean.Shrincs.fxmssHeight - (n + 1) = st.Depth'.toNat ∨
        (!decide (st.Shape' = W8 1) ∧ index.toNat = 1)) := hnot
    have hspecnode : BtcLean.Shrincs.fxmssNode sk index.toNat (n + 1) pkSeed
        (decide (st.Shape' = W8 1)) st.Depth'.toNat =
        BtcLean.Shrincs.hashH pkSeed (.fxmssTree (n + 1) index.toNat)
          (BtcLean.Shrincs.fxmssNode sk (2 * index.toNat) n pkSeed (decide (st.Shape' = W8 1))
              st.Depth'.toNat ++
            BtcLean.Shrincs.fxmssNode sk (2 * index.toNat + 1) n pkSeed (decide (st.Shape' = W8 1))
              st.Depth'.toNat) := by
      simp only [BtcLean.Shrincs.fxmssNode, hnot', ↓reduceIte, Nat.shiftLeft_eq, pow_one,
        Nat.mul_comm]
    rw [hspecnode]
    rcases hcase with hb | ⟨hb, hne⟩
    · have hdb : decide (st.Shape' = W8 1) = true := decide_eq_true hb
      simp only [hdb, Bool.not_true]
      wp_auto
      have hsub : (height - W8 1).toNat = n := by
        rw [BitVec.toNat_sub, show (W8 1 : w8).toNat = 1 from rfl]; omega
      have hl := shl1_u64 index (by omega)
      have hr := shl1_add1_u64 index hc1
      wp_apply ih (index <<< W64 1) (height - W8 1) hsub (by rw [hl]; exact hR0)
        $$ [Hr Hsk] as ⟨Hr, Hsk⟩
      · iframe
      wp_apply ih (index <<< W64 1 + W64 1) (height - W8 1) hsub (by rw [hr]; exact hR1)
        $$ [Hr Hsk] as ⟨Hr, Hsk⟩
      · iframe
      wp_apply wpFxmssTreeAddr K height index
      wp_apply wpH2Rep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) left_ptr right_ptr _ _
        (DFrac.own 1) (DFrac.own 1) (BtcLean.Shrincs.fxmssNode_length ..)
        (BtcLean.Shrincs.fxmssNode_length ..) $$ [Hr adrs left right] as ⟨Hr, Ha, Hl, Hrt⟩
      · iframe
      rw [hl, hr, hsub, hh]
      simp only [hdb]
      iapply HΦ
      iframe
    · have hdb : decide (st.Shape' = W8 1) = false := decide_eq_false hb
      simp only [hdb, Bool.not_false]
      wp_auto
      simp only [hne, decide_false]
      wp_auto
      have hsub : (height - W8 1).toNat = n := by
        rw [BitVec.toNat_sub, show (W8 1 : w8).toNat = 1 from rfl]; omega
      have hl := shl1_u64 index (by omega)
      have hr := shl1_add1_u64 index hc1
      wp_apply ih (index <<< W64 1) (height - W8 1) hsub (by rw [hl]; exact hR0)
        $$ [Hr Hsk] as ⟨Hr, Hsk⟩
      · iframe
      wp_apply ih (index <<< W64 1 + W64 1) (height - W8 1) hsub (by rw [hr]; exact hR1)
        $$ [Hr Hsk] as ⟨Hr, Hsk⟩
      · iframe
      wp_apply wpFxmssTreeAddr K height index
      wp_apply wpH2Rep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) left_ptr right_ptr _ _
        (DFrac.own 1) (DFrac.own 1) (BtcLean.Shrincs.fxmssNode_length ..)
        (BtcLean.Shrincs.fxmssNode_length ..) $$ [Hr adrs left right] as ⟨Hr, Ha, Hl, Hrt⟩
      · iframe
      rw [hl, hr, hsub, hh]
      simp only [hdb]
      iapply HΦ
      iframe

end
end ShrincsGo
end Perennial
