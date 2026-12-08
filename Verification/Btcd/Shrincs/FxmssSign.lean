import Shrincs.TreeSign

/-!
  # FXMSS signing

  `fxmssSign` signs a 32-byte digest with the WOTS+C key of leaf
  `(index, height)` through `wotsCSign`, returning `(nil, err)` when that
  fails, and otherwise appends the `255 - height` authentication-path nodes,
  the sibling at level `l` being `fxmssNode((index >> l) ^ 1, height + l)`.

  `fxmssNode`'s triple needs each sibling inside `FxmssNodeInRange`;
  `fxmssSibling_inRange` derives that from the same bound on the leaf, which
  the caller gets from `leafSelect`.

  The `_res` variants name the spec's result, so a caller can case on it
  before applying the triple; applying a triple whose postcondition matches
  on the unevaluated spec call makes Lean evaluate it.

  Checked claims:
  - `fxmssSibling_inRange`: every sibling on a leaf's path is in range.
  - `shr_xor1_u64`: Go's `uint64` sibling index is the spec's.
  - `wpWotsCSign_res`, `wpFxmssSign_res`: the triples with the result named.
  - `wpFxmssSign`: Go returns the extended slice and nil exactly when the
    spec's `fxmssSign` succeeds, with the spec's bytes appended, and
    `(nil, eG)` when it fails.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- Go's `uint64` expression `index >> level ^ 1`, for a `uint8` level, is
`(index >>> level) ^^^ 1`. -/
theorem shr_xor1_u64 (x : w64) (l : w8) :
    (x >>> W64 (uint.Z l) ^^^ W64 1).toNat = (x.toNat >>> l.toNat) ^^^ 1 := by
  rw [BitVec.toNat_xor, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
  have : l.toNat % 18446744073709551616 = l.toNat := Nat.mod_eq_of_lt (by omega)
  simp [uint.Z, W64, this]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

omit [GooseSemantics] [GooseInterp] go_gctx in
/-- The sibling `(index >>> level) ^^^ 1` at height `height + level` of a leaf
`(index, height)` in range is in range, for every level below the leaf's
depth `255 - height`. -/
theorem fxmssSibling_inRange (st : Structure) (index height level : Nat)
    (hin : FxmssNodeInRange st index height) (hl : level < 255 - height) :
    FxmssNodeInRange st ((index >>> level) ^^^ 1) (height + level) := by
  obtain ⟨h1, h2, h3, h4⟩ := hin
  refine ⟨by omega, by omega, fun hs => ?_, fun hs => ?_⟩
  · have hi := h3 hs
    have hw : 2 ^ (255 - height) = 2 ^ (255 - (height + level)) * 2 ^ level := by
      rw [← Nat.pow_add]; congr 1; omega
    have hsh : index >>> level < 2 ^ (255 - (height + level)) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos level), ← hw]
      exact hi
    exact Nat.xor_lt_two_pow hsh (Nat.one_lt_two_pow (by omega))
  · have hi := h4 hs
    rcases Nat.eq_zero_or_pos level with rfl | hpos
    · interval_cases index <;> decide
    · have : index >>> level = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt (lt_of_le_of_lt hi (Nat.one_lt_two_pow (by omega)))
      rw [this]; decide

/-- `wpWotsCSign` with the spec's result named `res`, so that callers can case
on it before applying the triple. -/
theorem wpWotsCSign_res (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8)
    (sig : GoSlice) (bs : List UInt8) (digest : Loc) (dg : List UInt8) (dd : DFrac)
    (skSeed : Loc) (sk : List UInt8) (dk : DFrac) (height : w8) (index : w64) (st : Structure)
    (eG : GoInterface) (heG : eG ≠ interface.nil) (hdg : dg.length = 32) (hsk : sk.length = 16)
    (res : Except BtcLean.Shrincs.ShrincsError (List UInt8))
    (hres : BtcLean.Shrincs.wotsCSign dg sk pkSeed height.toNat index.toNat
      (decide (st.Shape' = W8 1)) st.Depth'.toNat = res) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ sig ↦* ofU8 bs ∗
        ownSliceCap w8 sig (DFrac.own 1) ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsCSign"))
        (Val #sig)) (Val #digest)) (Val #skSeed)) (Val #height)) (Val #index)) (Val #st))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        hasherRep marshaled t pkSeed ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
        match res with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 (bs ++ x) ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ ∗ sig ↦* ofU8 bs ∗
            ownSliceCap w8 sig (DFrac.own 1) }} := by
  have := wpWotsCSign marshaled H t pkSeed sig bs digest dg dd skSeed sk dk height index st eG
    heG hdg hsk
  rw [hres] at this
  exact this

/-- For a hasher keyed to `pkSeed`, a 32-byte digest, a 16-byte secret seed, a
structure whose balanced depth is at most 64, a leaf `(index, height)` in
`FxmssNodeInRange`, and a non-nil `ErrGrindExhausted`,
`t.fxmssSign(sig, digest, skSeed, index, height, s)` returns the slice
extended by the spec's `fxmssSign` bytes and nil when that succeeds, and
`(nil, eG)` with the original slice untouched when it fails. -/
theorem wpFxmssSign (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics) (t : Loc)
    (pkSeed : List UInt8) (sig : GoSlice) (bs : List UInt8) (digest : Loc) (dg : List UInt8)
    (dd : DFrac) (skSeed : Loc) (sk : List UInt8) (dk : DFrac) (index : w64) (height : w8)
    (st : Structure) (eG : GoInterface) (heG : eG ≠ interface.nil) (hdg : dg.length = 32)
    (hsk : sk.length = 16) (hbal : st.Shape' = W8 1 → st.Depth'.toNat ≤ 64)
    (hin : FxmssNodeInRange st index.toNat height.toNat) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ sig ↦* ofU8 bs ∗
        ownSliceCap w8 sig (DFrac.own 1) ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"fxmssSign"))
        (Val #sig)) (Val #digest)) (Val #skSeed)) (Val #index)) (Val #height)) (Val #st))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        hasherRep marshaled t pkSeed ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
        match BtcLean.Shrincs.fxmssSign dg sk index.toNat height.toNat pkSeed
            (decide (st.Shape' = W8 1)) st.Depth'.toNat with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 (bs ++ x) ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ ∗ sig ↦* ofU8 bs ∗
            ownSliceCap w8 sig (DFrac.own 1) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := K.structure_type; have := K.shape_type
  iintro %Φ ⟨#Hpkg, Hr, Hs, Hcap, Hd, Hsk, #Hg⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  rcases hw : BtcLean.Shrincs.wotsCSign dg sk pkSeed height.toNat index.toNat
      (decide (st.Shape' = W8 1)) st.Depth'.toNat with err | w
  · wp_apply wpWotsCSign_res marshaled H t pkSeed sig bs digest dg dd skSeed sk dk height index
      st eG heG hdg hsk _ hw $$ [Hr Hs Hcap Hd Hsk] as %s1 %e1 ⟨Hr, Hd, Hsk, %he, Hs, Hcap⟩
    · iframe; iexact Hg
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨i, rfl⟩ : ∃ i, e1 = GoInterface.ok i := by
      cases e1 with
      | nil => exact absurd rfl heG
      | ok i => exact ⟨i, rfl⟩
    wp_auto
    have hspec : BtcLean.Shrincs.fxmssSign dg sk index.toNat height.toNat pkSeed
        (decide (st.Shape' = W8 1)) st.Depth'.toNat = .error err := by
      unfold BtcLean.Shrincs.fxmssSign; rw [hw]; rfl
    rw [hspec]
    iapply HΦ
    dsimp only
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  wp_apply wpWotsCSign_res marshaled H t pkSeed sig bs digest dg dd skSeed sk dk height index
    st eG heG hdg hsk _ hw $$ [Hr Hs Hcap Hd Hsk] as %s1 %e1 ⟨Hr, Hd, Hsk, %he, Hs, Hcap⟩
  · iframe; iexact Hg
  subst he
  wp_auto
  have hdep : (W8 255 - height).toNat = 255 - height.toNat := by
    rw [BitVec.toNat_sub, show (W8 255 : w8).toNat = 255 from rfl]
    have := height.isLt; omega
  set f := fun l => BtcLean.Shrincs.fxmssNode sk ((index.toNat >>> l) ^^^ 1) (height.toNat + l)
    pkSeed (decide (st.Shape' = W8 1)) st.Depth'.toNat with hf
  have hflen : ∀ l, (f l).length = 16 := fun l => BtcLean.Shrincs.fxmssNode_length ..
  set pre := bs ++ w with hpre
  ihave IH : iprop(∃ (r iv : w8) (sg : GoSlice),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "level" ∷ level_ptr ↦ iv ∗ "sig" ∷ sig_ptr ↦ sg ∗
      "Hs" ∷ sg ↦* ofU8 (pre ++ BtcLean.Shrincs.concat ((List.range r.toNat).map f)) ∗
      "Hcap" ∷ ownSliceCap w8 sg (DFrac.own 1) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "Hsk" ∷ skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
      "%Hr" ∷ ⌜r.toNat ≤ 255 - height.toNat⌝) $$ [«$range_i» level sig Hs Hcap Hr Hsk]
  · iexists _, _, _
    iframe
    rw [show (zero_val w8 : w8).toNat = 0 from rfl]
    simp only [List.range_zero, List.map_nil, BtcLean.Shrincs.concat, List.flatten_nil,
      List.append_nil]
    iframe
    ipureintro; omega
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z (W8 255 - height)
  · have hr : r.toNat < 255 - height.toNat := by
      have h1 : (r.toNat : Int) < ((W8 255 - height).toNat : Int) := hlt
      omega
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    have hidx := shr_xor1_u64 index r
    have hhr : (height + r).toNat = height.toNat + r.toNat := by
      rw [BitVec.toNat_add]; omega
    wp_apply wpFxmssNode marshaled H HS t pkSeed skSeed sk dk st hbal hsk
      (height.toNat + r.toNat) (index >>> W64 (uint.Z r) ^^^ W64 1) (height + r) hhr
      (by rw [hidx]; exact fxmssSibling_inRange st _ _ _ hin hr)
      $$ [Hpkg Hr Hsk] as ⟨Hr, Hsk⟩
    · iframe
    rw [hidx, hhr]
    wp_apply wpAppendNode _ _ sibling_ptr (f r.toNat) (DFrac.own 1) (hflen _)
      $$ [Hs Hcap sibling] as %s' ⟨Hs, Hcap, sibling⟩
    · iframe
    wp_auto
    wp_for_post
    iframe
    iexists (r + W8 1), r, s'
    have hr1 : (r + W8 1).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, show (W8 1 : w8).toNat = 1 from rfl]; omega
    rw [hr1, List.range_succ, List.map_append, List.map_singleton]
    simp only [BtcLean.Shrincs.concat, List.flatten_append, List.flatten_singleton,
      List.append_assoc]
    iframe
    ipureintro; omega
  have hr : r.toNat = 255 - height.toNat := by
    have : ¬ (r.toNat : Int) < ((W8 255 - height).toNat : Int) := hlt
    omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  rw [hr]
  have hfh : BtcLean.Shrincs.fxmssHeight = 255 := by decide
  have hspec : BtcLean.Shrincs.fxmssSign dg sk index.toNat height.toNat pkSeed
      (decide (st.Shape' = W8 1)) st.Depth'.toNat =
      .ok (w ++ BtcLean.Shrincs.concat ((List.range (255 - height.toNat)).map f)) := by
    unfold BtcLean.Shrincs.fxmssSign; rw [hw, hfh]; rfl
  rw [hspec]
  iapply HΦ
  dsimp only
  rw [hpre, List.append_assoc]
  iframe
  ipureintro; rfl

/-- `wpFxmssSign` with the spec's result named `res`, so that callers can case
on it before applying the triple. -/
theorem wpFxmssSign_res (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics) (t : Loc)
    (pkSeed : List UInt8) (sig : GoSlice) (bs : List UInt8) (digest : Loc) (dg : List UInt8)
    (dd : DFrac) (skSeed : Loc) (sk : List UInt8) (dk : DFrac) (index : w64) (height : w8)
    (st : Structure) (eG : GoInterface) (heG : eG ≠ interface.nil) (hdg : dg.length = 32)
    (hsk : sk.length = 16) (hbal : st.Shape' = W8 1 → st.Depth'.toNat ≤ 64)
    (hin : FxmssNodeInRange st index.toNat height.toNat)
    (res : Except BtcLean.Shrincs.ShrincsError (List UInt8))
    (hres : BtcLean.Shrincs.fxmssSign dg sk index.toNat height.toNat pkSeed
      (decide (st.Shape' = W8 1)) st.Depth'.toNat = res) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ sig ↦* ofU8 bs ∗
        ownSliceCap w8 sig (DFrac.own 1) ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"fxmssSign"))
        (Val #sig)) (Val #digest)) (Val #skSeed)) (Val #index)) (Val #height)) (Val #st))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        hasherRep marshaled t pkSeed ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
        match res with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 (bs ++ x) ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ ∗ sig ↦* ofU8 bs ∗
            ownSliceCap w8 sig (DFrac.own 1) }} := by
  have := wpFxmssSign marshaled H HS t pkSeed sig bs digest dg dd skSeed sk dk index height st
    eG heG hdg hsk hbal hin
  rw [hres] at this
  exact this

end
end ShrincsGo
end Perennial
