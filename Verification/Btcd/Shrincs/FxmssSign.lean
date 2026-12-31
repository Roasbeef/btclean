import Shrincs.TreeKeygen
import Shrincs.WotsSign

/-!
  # FXMSS signing

  Go's `signStateful` calls `wotsCSign` and then `fxmssAuthPath`. The
  specification composes these steps in `fxmssSign`. Naming the result of
  the first step lets the caller split on success before evaluating the
  authentication path.

  Checked claims:
  * `fxmssSibling_inRange` keeps each sibling on a leaf's path in range.
  * `shr_xor1_u64` computes the sibling index.
  * `wpWotsCSign_res` gives the result of the WOTS+C step.
  * `fxmssSign_of_error` and `fxmssSign_of_ok` give the outcome of the
    specification for each result of that step.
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
    (H : HasherHyps (GF := GF) marshaled) (HP : SliceToNodePtrContract (GF := GF))
    (t : Loc) (pkSeed : List UInt8)
    (sig : GoSlice) (bs : List UInt8) (digest : Loc) (dg : List UInt8) (dd : DFrac)
    (ls : Loc) (sk : List UInt8) (dk : DFrac) (height : w8) (index : w64) (st : Structure)
    (eG : GoInterface) (heG : eG ≠ interface.nil) (hdg : dg.length = 32) (hsk : sk.length = 16)
    (hshape : st.Shape' = W8 0 ∨ st.Shape' = W8 1)
    (res : Except BtcLean.Shrincs.ShrincsError (List UInt8))
    (hres : BtcLean.Shrincs.wotsCSign dg sk pkSeed height.toNat index.toNat
      (decide (st.Shape' = W8 1)) st.Depth'.toNat = res) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ chainStartsState ∗ sig ↦* ofU8 bs ∗
        ownSliceCap w8 sig (DFrac.own 1) ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
        ls ↦{dk} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsCSign"))
        (Val #sig)) (Val #digest)) (Val #ls)) (Val #height)) (Val #index))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        hasherRep marshaled t pkSeed ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
        ls ↦{dk} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        match res with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 (bs ++ x) ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ ∗ sig ↦* ofU8 bs ∗
            ownSliceCap w8 sig (DFrac.own 1) }} := by
  have := wpWotsCSign marshaled H HP t pkSeed sig bs digest dg dd ls sk dk height index st
    eG heG hdg hsk hshape
  rw [hres] at this
  exact this

end

open BtcLean.Shrincs in
/-- An unsuccessful WOTS+C grind returns the same error from FXMSS signing. -/
theorem fxmssSign_of_error {dg sk pk : List UInt8} {i h d : Nat} {bal : Bool} {e : ShrincsError}
    (hw : wotsCSign dg sk pk h i bal d = .error e) :
    fxmssSign dg sk i h pk bal d = .error e := by
  unfold fxmssSign
  rw [hw]
  rfl

open BtcLean.Shrincs in
/-- A successful WOTS+C signature is followed by the sibling nodes from leaf to root. -/
theorem fxmssSign_of_ok {dg sk pk w : List UInt8} {i h d : Nat} {bal : Bool}
    (hw : wotsCSign dg sk pk h i bal d = .ok w) :
    fxmssSign dg sk i h pk bal d =
      .ok (w ++ concat ((List.range (fxmssHeight - h)).map fun l =>
        fxmssNode sk ((i >>> l) ^^^ 1) (h + l) pk bal d)) := by
  unfold fxmssSign
  rw [hw]
  rfl

end ShrincsGo
end Perennial
