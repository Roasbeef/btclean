import Shrincs.Sha256Marshal
import Shrincs.MessageHash

/-!
  # `newHasher`: a hasher keyed to `pk_seed`

  `newHasher(pkSeed)` hashes `pk_seed ‖ 0^48`, one SHA-256 block, saves the
  state with `h.(encoding.BinaryMarshaler).MarshalBinary()` and returns a
  hasher holding the digest and the saved state. The type assertion succeeds
  because `*sha256.Digest` has `MarshalBinary` in its method set (checked by
  `go_type_set`), and `MarshalBinary` returns a `nil` error
  (`wpMarshalBinary`), so the `panic` branch is not taken.

  The postcondition is the unfolding of the hasher representation the hash
  triples take: `t.h` is a SHA-256 digest, and `t.midstate` holds bytes `ms`
  with `marshaledSha256 (pk_seed ‖ 0^48) ms`, the relation
  `unmarshalContract_of` proves `UnmarshalContract` for. The proof rests on
  `ShrincsCode`, `Sha256MarshalCode` and the Script proofs' SHA-256
  hypotheses.

  Checked claims:
  - `wpNewHasher`: `newHasher(pk)` returns such a hasher and gives the
    `pk_seed` array back.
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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `newHasher(pk)` for a 16-byte array holding `pkSeed` returns a new hasher
`t` whose `h` is a SHA-256 digest and whose `midstate` holds bytes `ms` with
`marshaledSha256 (pkSeed ‖ 0^48) ms`, and gives the array back. -/
theorem wpNewHasher (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (M : Sha256MarshalCode)
    (pk : Loc) (pkSeed : List UInt8) (dpk : DFrac) :
    {{ (sha256Pkg ∗ pk ↦{dpk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) : IProp GF) }}
      (App (Val (@! newHasher)) (Val #pk))
    {{ (t : Loc), RET #t; pk ↦{dpk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ∃ (v : hasher) (ii : GoInterfaceOk) (bs ms : List w8) (dq : DFrac),
          t ↦ v ∗ ⌜v.h' = interface.ok ii⌝ ∗ sha256Digest ii bs ∗ v.midstate' ↦*{dq} ms ∗
          ⌜marshaledSha256 (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) ms⌝ }} := by
  have := KS.hash_type; have := KS.digest_type; have := K.node_type; have := K.hasher_type
  have := K.newHasher_unfold; have := K.binaryMarshaler_type
  wp_start as Hpk
  wp_auto
  wp_apply (wpHashNew KS E) as %p ⟨%v, Hp, %Hv⟩
  ihave #Hw := digestWriteSpec KS E (interface.mk (go.GoType.PointerType Digest.ty) #p) $$ Hpkg
  set ii := interface.mk (go.GoType.PointerType Digest.ty) #p with hii
  ihave Hd : iprop(sha256Digest (GF := GF) ii []) $$ [Hp]
  · iexists p, v; iframe; ipureintro; exact ⟨rfl, Hv⟩
  wp_apply (wpWriteArray ii (sha256Digest ii) [] pk 16 (ofU8 pkSeed) dpk (by norm_num))
    $$ [Hd Hpk] as ⟨Hd, Hpk⟩
  · iframe; iframe Hw
  wp_apply (wp_slice_make2 (V := w8) (st := go.byte.SliceType) (t := go.byte) (W64 48))
    as %zs ⟨Hzs, -⟩
  · ipureintro; decide
  wp_apply (TxscriptSighash.writeSpec_write (GF := GF) ii (sha256Digest ii) _ zs _ _)
    $$ [Hd Hzs] as ⟨Hd, Hzs⟩
  · iframe; iframe Hw
  have hts : go.typeSetContains (go.GoType.PointerType Digest.ty)
      encoding.BinaryMarshaler.ty = true := by go_type_set
  simp only [hts, ↓reduceIte]
  wp_auto
  icases Hd with ⟨%q, %d, %Hii, Hq, %Hd⟩
  simp only [hii, GoInterfaceOk.mk.injEq, _root_.true_and] at Hii
  have hpq : p = q := go.intoVal_inj Hii
  subst hpq
  have hnx : 0 ≤ sint.Z d.nx' ∧ sint.Z d.nx' ≤ 64 := by
    have := Hd.1.2.1; omega
  wp_apply wpMarshalBinary M KS p d Hd.2.2 hnx $$ [Hq] as %ms ⟨Hq, Hms, -⟩
  · iframe
  have hpre : [] ++ ofU8 pkSeed ++ List.replicate 48 (zero_val w8) =
      ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) := by
    simp [ofU8, BtcLean.Shrincs.zeros, BtcLean.Shrincs.replicate]
    rfl
  rw [hpre] at Hd
  iapply HΦ
  iframe
  iexists ii, ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)
  isplitr
  · ipureintro; rfl
  isplitl [Hq]
  · iexists p, d
    iframe
    ipureintro; exact ⟨rfl, Hd⟩
  ipureintro
  exact ⟨d, Hd, rfl⟩

end
end ShrincsGo
end Perennial
