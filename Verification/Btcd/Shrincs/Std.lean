import ShrincsGoose
import Txscript.Crypto.Hash.Sha256

/-!
  # Arrays and sub-slices for the SHRINCS proofs

  The SHRINCS code works on fixed arrays (`address` is `[22]byte`, `node` is
  `[16]byte`) and passes sub-slices `a[lo:hi]` of them to callees such as
  `binary.BigEndian.PutUint32`. `array_window` cuts such a window out of an
  array points-to as the slice the `Slice` step returns, together with the wand
  that puts new contents back. `slice_array_under` re-states Perennial's array
  slicing step at the `under` tag, so that slicing a named array type steps
  through `slice_underlying`, as `TxscriptSighash.slice_array_under` does for
  the Script proofs.

  Checked claims:
  * `array_cast`: array points-tos with equal length indices are equal.
  * `array_window`: an array points-to splits into the window `a[lo:hi]` as a
    slice and a wand that restores the array with new window contents.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace ShrincsGo

/-- Slicing an array is also a step at the `under` tag, so that slicing a value
of a named array type (`address`, `node`) steps through Perennial's
`slice_underlying`. It is Perennial's `slice_array_step`, re-tagged. -/
instance (priority := high) slice_array_under [GooseExts] [GooseSemantics] [GoGlobalContext]
    [GoLocalContext]
    [go.Semantics] (n : Int) (elem_type : go.GoType) (p : Loc)
    (low high : w64) {V : Type} {zv : ZeroVal V} [TypeRepr elem_type V] :
    ⟦Slice (go.ArrayType n elem_type), (#p, #low, #high)⟧ ⤳[under]
      (if 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧ sint.Z high ≤ n then
          #(slice.mk (arrayIndexRef V (sint.Z low) p) (high - low) (W64 n - low))
        else Panic "slice bounds out of range") :=
  ⟨go.slice_array_step n elem_type p low high⟩

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]

/-- Two array points-tos whose length indices are equal integers are the same
assertion. -/
theorem array_cast (l : Loc) {a b : Int} (h : a = b) (vs : List V) (dq : DFrac) :
    typedPointsto (GF := GF) l (array.mk a vs) dq ⊣⊢ typedPointsto l (array.mk b vs) dq := by
  subst h; exact .rfl

/-- An array of `n` elements at `l` splits into the slice `a[lo:hi]`, as the
`Slice` step on an array pointer builds it, holding `vs[lo:hi]`, and a wand that
takes back any `hi - lo` elements in that slice and returns the array with them
in place of `vs[lo:hi]`. -/
theorem array_window (l : Loc) (n lo hi : Nat) (vs : List V) (dq : DFrac)
    (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : n < 2 ^ 63) :
    typedPointsto (GF := GF) l (array.mk (n : Int) vs) dq ⊢
      slice.mk (arrayIndexRef V (lo : Int) l) (W64 (hi : Int) - W64 (lo : Int))
          (W64 (n : Int) - W64 (lo : Int)) ↦*{dq} ((vs.drop lo).take (hi - lo)) ∗
        (∀ ws : List V, ⌜ws.length = hi - lo⌝ -∗
          slice.mk (arrayIndexRef V (lo : Int) l) (W64 (hi : Int) - W64 (lo : Int))
            (W64 (n : Int) - W64 (lo : Int)) ↦*{dq} ws -∗
          typedPointsto l (array.mk (n : Int) (vs.take lo ++ ws ++ vs.drop hi)) dq) := by
  iintro H
  icases array_len _ _ _ _ $$ H with %Hlen
  icases typedPointsto_not_null_dup _ _ _ $$ H with ⟨H, %Hnn⟩
  have hlo' : sint.Z (W64 (lo : Int)) = (lo : Int) := by
    simp only [sint.Z, W64, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  have hlon : sint.nat (W64 (lo : Int)) = lo := by
    simp only [sint.nat, hlo']; omega
  have e1 := (array_split (V := V) (GF := GF) (W64 (lo : Int)) l dq (n : Int) (array.mk (n : Int)
      vs)
    (by omega)).1
  simp only [hlo', hlon] at e1
  icases e1 $$ H with ⟨H1, H2⟩
  ihave H1 := (array_cast l hlo' _ dq).1 $$ H1
  ihave H2 := (array_cast _ (show (n : Int) - sint.Z (W64 (lo : Int)) = (n : Int) - (lo : Int) by
    rw [hlo']) _ dq).1 $$ H2
  have hk' : sint.Z (W64 ((hi - lo : Nat) : Int)) = ((hi - lo : Nat) : Int) := by
    simp only [sint.Z, W64, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  have hkn : sint.nat (W64 ((hi - lo : Nat) : Int)) = hi - lo := by
    simp only [sint.nat, hk']; omega
  have e2 := (array_split (V := V) (GF := GF) (W64 ((hi - lo : Nat) : Int))
    (arrayIndexRef V (lo : Int) l) dq _
    (array.mk ((n : Int) - (lo : Int)) (vs.drop lo)) (by omega)).1
  simp only [hk', hkn] at e2
  icases e2 $$ H2 with ⟨H2, H3⟩
  ihave H2 := (array_cast _ hk' _ dq).1 $$ H2
  ihave H3 := (array_cast _ (show (n : Int) - (lo : Int) - sint.Z (W64 ((hi - lo : Nat) : Int)) =
    (n : Int) - (lo : Int) - ((hi - lo : Nat) : Int) by rw [hk']) _ dq).1 $$ H3
  have hsub : W64 (hi : Int) - W64 (lo : Int) = W64 ((hi - lo : Nat) : Int) := by
    apply BitVec.eq_of_toInt_eq; simp only [W64, BitVec.toInt_sub,
        BitVec.toInt_ofInt]; push_cast [Nat.cast_sub hlo]; simp
  rw [hsub]
  ihave Hm := crypto.sha1.slice_of_array (GF := GF) _ (hi - lo) (by omega) _ dq
    (W64 (n : Int) - W64 (lo : Int)) (by
      have hc : W64 (n : Int) - W64 (lo : Int) = W64 ((n - lo : Nat) : Int) := by
        apply BitVec.eq_of_toInt_eq
        simp only [W64, BitVec.toInt_sub, BitVec.toInt_ofInt]; push_cast [Nat.cast_sub (le_trans
            hlo hhi)]; simp
      have hc' : sint.Z (W64 ((n - lo : Nat) : Int)) = ((n - lo : Nat) : Int) := by
        simp only [sint.Z, W64, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
      rw [hk', hc, hc']; omega) $$ H2
  iframe Hm
  iintro %ws %Hws Hws
  ihave Hws := crypto.sha1.array_of_slice (GF := GF) _ (hi - lo) (by omega) ws dq _
    (fun h => Hnn (go.arrayIndexRef_null_inv _ _ _ h)) $$ Hws
  ihave Hws := (array_cast _ hk'.symm _ dq).1 $$ Hws
  have e3 := crypto.sha1.array_join (GF := GF) (arrayIndexRef V (lo : Int) l)
    (W64 ((hi - lo : Nat) : Int)) ((n : Int) - (lo : Int)) ws
    ((vs.drop lo).drop (hi - lo)) dq (by omega) (by rw [hkn]; exact Hws)
  simp only [hk'] at e3
  ihave H3 := (array_cast _ (show (n : Int) - (lo : Int) - ((hi - lo : Nat) : Int) =
    (n : Int) - (lo : Int) - sint.Z (W64 ((hi - lo : Nat) : Int)) by rw [hk']) _ dq).1 $$ H3
  ihave H23 := e3 $$ [Hws H3]
  · iframe Hws H3
  ihave H1 := (array_cast _ hlo'.symm _ dq).1 $$ H1
  ihave H23 := (array_cast _ (show (n : Int) - (lo : Int) = (n : Int) - sint.Z (W64 (lo : Int)) by
    rw [hlo']) _ dq).1 $$ H23
  have e4 := crypto.sha1.array_join (GF := GF) l (W64 (lo : Int)) (n : Int) (vs.take lo)
    (ws ++ (vs.drop lo).drop (hi - lo)) dq (by omega) (by rw [hlon]; simp; omega)
  simp only [hlo'] at e4
  ihave H := e4 $$ [H1 H23]
  · iframe H1 H23
  rw [List.drop_drop, show lo + (hi - lo) = hi by omega, List.append_assoc]
  iexact H
end
end ShrincsGo
end Perennial
