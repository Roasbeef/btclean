import Shrincs.VerifyStateless
import Shrincs.VerifyStateful

/-!
  # SHRINCS verification

  `Verify(msg, sig, ctx, pk)` rejects an empty signature and a context longer
  than 255 bytes, then sends a signature whose first byte is 255 to
  `verifyStateless` without that byte and every other signature to
  `verifyStateful`. This module proves it returns the spec's
  `shrincsVerify` on the 48-byte public key `pkSeed ‖ slRoot ‖ sfRoot`, on any
  message, signature and context slice.

  Checked claims:
  - `shrincsVerify_publicKeyOf`: the spec's verification on the concatenated
    key, split into its three branches.
  - `wpVerify`: `Verify` returns `shrincsVerify`.
  - `wpVerify_of`: the same, with `UnmarshalContract` discharged, so it rests
    on the code assumptions, the Script proofs' SHA-256 hypotheses, the
    three semantics hypotheses `SliceU32Semantics`, `SliceToNodeContract`
    and `ArrayEqSemantics`, and the three conversion contracts
    `SliceToNodePtrContract`, `SliceToBytesContract 560` and
    `SliceToBytesContract 512`.

  The three semantics hypotheses are consistent with `go.Semantics`:
  `semanticsHypotheses_consistent` (in `SemanticsConsistent.lean`) builds,
  from any model of `go.Semantics` and the code assumptions with an
  idempotent underlying-type function, one in which they and the code
  assumptions all hold. The three conversion contracts state Go's
  slice-to-array and slice-to-array-pointer conversions, which the pinned
  Perennial has no step for, and have no such consistency proof yet.
  `RecordApprovedSpec` is outside that result.

  Both triples hold `chainEndsState` in their precondition: the package
  variable `chainEnds` holds 35 fifteens, read-only. The package `init` that
  fills it is translated but has no proof here, so a caller that has run it
  supplies the fact, as with `sha256Pkg`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- On the 48-byte key `pkSeed ‖ slRoot ‖ sfRoot` of three 16-byte fields, the
spec's verification is `false` for a context longer than 255 bytes or an empty
signature; for a signature whose first byte is 255 it is `slhDsaVerify (sfRoot
++ m)` of the rest; and for any other signature it is `shrincsVerifyStateful`
at the height in its first byte. -/
theorem shrincsVerify_publicKeyOf (m s c pkSeed slRoot sfRoot : List UInt8)
    (hps : pkSeed.length = 16) (hsl : slRoot.length = 16) (hsf : sfRoot.length = 16) :
    BtcLean.Shrincs.shrincsVerify m s c (pkSeed ++ slRoot ++ sfRoot) =
      (if c.length > 255 then false
       else if s = [] then false
       else if (s.headD 0).toNat = 255 then
         BtcLean.Shrincs.slhDsaVerify (sfRoot ++ m) s.tail c pkSeed slRoot
       else
         BtcLean.Shrincs.shrincsVerifyStateful m s c pkSeed slRoot sfRoot (s.headD 0).toNat) := by
  have h48 : (pkSeed ++ slRoot ++ sfRoot).length = 48 := by simp [hps, hsl, hsf]
  have e1 : BtcLean.Shrincs.slice (pkSeed ++ slRoot ++ sfRoot) 0 16 = pkSeed := by
    simp [BtcLean.Shrincs.slice, hps]
  have e2 : BtcLean.Shrincs.slice (pkSeed ++ slRoot ++ sfRoot) 16 32 = slRoot := by
    simp [BtcLean.Shrincs.slice, hps, hsl]
  have e3 : BtcLean.Shrincs.slice (pkSeed ++ slRoot ++ sfRoot) 32 48 = sfRoot := by
    simp only [BtcLean.Shrincs.slice]
    rw [List.drop_left' (by simp [hps, hsl])]
    exact List.take_of_length_le (by omega)
  have hh : BtcLean.Shrincs.fxmssHeight = 255 := rfl
  cases s with
  | nil =>
    simp only [BtcLean.Shrincs.shrincsVerify, h48, ne_eq, not_true_eq_false, ↓reduceIte]
  | cons b rest =>
    simp only [BtcLean.Shrincs.shrincsVerify, h48, e1, e2, e3, hh, ne_eq, not_true_eq_false,
      ↓reduceIte, reduceCtorEq, List.headD_cons, List.tail_cons]
    by_cases h1 : c.length > 255 <;> by_cases h2 : b.toNat = 255 <;> simp only [h1, h2]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`Verify` is the spec's SHRINCS verification.** For a message, signature
and context slice holding `m`, `s` and `c`, and a public key whose fields hold
16-byte `pkSeed`, `slRoot` and `sfRoot`, with `chainEnds` holding 35
fifteens, `Verify(msg, sig, ctx, pk)` returns `shrincsVerify m s c (pkSeed ++
slRoot ++ sfRoot)` and gives every input back. The message, context and key
are held at one valid fraction `dq`. -/
theorem wpVerify (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HC : SliceToNodeContract (GF := GF))
    (HP : SliceToNodePtrContract (GF := GF)) (HA : SliceToBytesContract (GF := GF) 560)
    (HB : SliceToBytesContract (GF := GF) 512) (HE : ArrayEqSemantics)
    (msg sig ctx : GoSlice) (m s c : List UInt8) (ds dq : DFrac) (hdq : ✓ dq) (pk : Loc)
    (pkSeed slRoot sfRoot : List UInt8) (hps : pkSeed.length = 16) (hsl : slRoot.length = 16)
    (hsf : sfRoot.length = 16) :
    {{ (sha256Pkg ∗ chainEndsState ∗ msg ↦*{dq} ofU8 m ∗ sig ↦*{ds} ofU8 s ∗ ctx ↦*{dq} ofU8 c ∗
        pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot : IProp GF) }}
      (App (App (App (App (Val (@! Verify)) (Val #msg)) (Val #sig)) (Val #ctx)) (Val #pk))
    {{ RET #(BtcLean.Shrincs.shrincsVerify m s c (pkSeed ++ slRoot ++ sfRoot));
        msg ↦*{dq} ofU8 m ∗ sig ↦*{ds} ofU8 s ∗ ctx ↦*{dq} ofU8 c ∗
        pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot }} := by
  have K := H.code
  have := K.Verify_unfold
  rw [shrincsVerify_publicKeyOf m s c pkSeed slRoot sfRoot hps hsl hsf]
  wp_start as ⟨#Hce, Hm, Hs, Hc, Hpk⟩
  ihave %Hsl := ownSlice_len $$ Hs
  ihave %Hsw := ownSlice_wf $$ Hs
  ihave %Hcl := ownSlice_len $$ Hc
  wp_auto
  have hslen : s.length = (sint.Z sig.len).toNat := by simpa [ofU8] using Hsl.1
  have hcl : c.length = (sint.Z ctx.len).toNat := by simpa [ofU8] using Hcl.1
  by_cases hs0 : sig.len = W64 0
  · simp only [hs0, _root_.decide_true]
    wp_auto
    have hnil : s = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [hslen, hs0]; rfl
    simp only [hnil, ↓reduceIte, ite_self]
    iapply HΦ; iframe
  simp only [hs0, decide_false]
  wp_auto
  have h255 : sint.Z (W64 255) = 255 := rfl
  by_cases hc : sint.Z (W64 255) < sint.Z ctx.len
  · simp only [hc, _root_.decide_true]
    wp_auto
    simp only [show c.length > 255 by omega, ↓reduceIte]
    iapply HΦ; iframe
  simp only [hc, decide_false]
  wp_auto
  have hlen0 : 0 < sint.Z sig.len := by
    have : sint.Z sig.len ≠ 0 := fun h => hs0 (BitVec.eq_of_toInt_eq (by rw [← sint.Z]; exact h))
    omega
  obtain ⟨b, rest, rfl⟩ : ∃ b rest, s = b :: rest := by
    match s, hslen with
    | b :: rest, _ => exact ⟨b, rest, rfl⟩
    | [], h => simp at h; omega
  have hrl : rest.length + 1 = (sint.Z sig.len).toNat := by simpa using hslen
  have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sig.len := by
    rw [show sint.Z (W64 0) = 0 from rfl]; omega
  simp only [hb0, _root_.and_self, ↓reduceIte, show ¬ c.length > 255 by omega, reduceCtorEq,
    List.headD_cons, List.tail_cons]
  wp_apply wp_load_slice_index sig (sint.Z (W64 0)) _ ds b.toBitVec hb0.1 $$ [Hs] with Hs
  · iframe; ipureintro; rfl
  have hbit : (b.toBitVec = W8 255) ↔ b.toNat = 255 := by
    rw [← BitVec.toNat_inj]; rfl
  by_cases hb : b.toNat = 255
  · simp only [hbit.2 hb, _root_.decide_true, hb, ↓reduceIte]
    wp_auto
    have h1 : sint.Z (W64 1) = 1 := rfl
    have hb1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z sig.len ∧
        sint.Z sig.len ≤ sint.Z sig.cap := by
      rw [h1]; omega
    simp only [hb1, _root_.and_self, ↓reduceIte]
    have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 1) sig.len sig ds
      (ofU8 (b :: rest)) ⟨by rw [h1]; omega, by rw [h1]; omega, le_refl _⟩
    rw [show sint.nat (W64 1) = 1 from rfl,
      show sint.nat sig.len = rest.length + 1 by rw [hrl], subslice_ofU8] at hsplit
    have hrest : BtcLean.Shrincs.slice (b :: rest) 1 (rest.length + 1) = rest := by
      simp [BtcLean.Shrincs.slice]
    rw [hrest] at hsplit
    icases hsplit.1 $$ Hs with ⟨G1, G2, G3⟩
    wp_auto
    wp_apply wpVerifyStateless H M HS HC HP HA HE msg _ ctx m rest c ds dq hdq pk pkSeed slRoot
      sfRoot hsf $$ [Hpkg Hm G2 Hc Hpk] as ⟨Hm, G2, Hc, Hpk⟩
    · iframe; iexact Hce
    ihave Hs := hsplit.2 $$ [G1 G2 G3]
    · iframe
    iapply HΦ; iframe
  simp only [hbit, hb, decide_false, ↓reduceIte]
  wp_auto
  wp_apply wpVerifyStateful H M HC HP HB HE msg sig ctx m (b :: rest) c ds dq hdq pk pkSeed
    slRoot sfRoot hsl $$ [Hpkg Hm Hs Hc Hpk] as ⟨Hm, Hs, Hc, Hpk⟩
  · iframe; iexact Hce
  rw [List.headD_cons]
  iapply HΦ; iframe

/-- **`Verify` is the spec's SHRINCS verification, on the code and SHA-256
hypotheses alone.** `wpVerify` with its hasher hypotheses built from the
SHRINCS and SHA-256 code assumptions, the SHA-256 marshalling code
assumptions, and `UnmarshalContract` discharged by `unmarshalContract_of`:
`Verify(msg, sig, ctx, pk)` returns `shrincsVerify m s c (pkSeed ++ slRoot ++
sfRoot)` and gives every input back. The triple is partial correctness, a nil
`pk` is outside it (the precondition owns its fields, and Go panics on a nil
key), and the precondition includes `sha256Pkg` and `chainEndsState`. -/
theorem wpVerify_of (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HC : SliceToNodeContract (GF := GF))
    (HP : SliceToNodePtrContract (GF := GF)) (HA : SliceToBytesContract (GF := GF) 560)
    (HB : SliceToBytesContract (GF := GF) 512) (HE : ArrayEqSemantics)
    (msg sig ctx : GoSlice) (m s c : List UInt8) (ds dq : DFrac) (hdq : ✓ dq) (pk : Loc)
    (pkSeed slRoot sfRoot : List UInt8) (hps : pkSeed.length = 16) (hsl : slRoot.length = 16)
    (hsf : sfRoot.length = 16) :
    {{ (sha256Pkg ∗ chainEndsState ∗ msg ↦*{dq} ofU8 m ∗ sig ↦*{ds} ofU8 s ∗ ctx ↦*{dq} ofU8 c ∗
        pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot : IProp GF) }}
      (App (App (App (App (Val (@! Verify)) (Val #msg)) (Val #sig)) (Val #ctx)) (Val #pk))
    {{ RET #(BtcLean.Shrincs.shrincsVerify m s c (pkSeed ++ slRoot ++ sfRoot));
        msg ↦*{dq} ofU8 m ∗ sig ↦*{ds} ofU8 s ∗ ctx ↦*{dq} ofU8 c ∗
        pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot }} :=
  wpVerify ⟨K, KS, E, hR, unmarshalContract_of M KS, appendContract_of M KS⟩
      M HS HC HP HA HB HE msg sig ctx m s c ds dq hdq pk
    pkSeed slRoot sfRoot hps hsl hsf

end
end ShrincsGo
end Perennial
