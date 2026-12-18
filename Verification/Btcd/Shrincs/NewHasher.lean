import Shrincs.Sha256Marshal
import Shrincs.MessageHash
import Shrincs.HasherRep

/-!
  # `newHasher`: a hasher keyed to `pk_seed`

  `newHasher(pkSeed)` copies `pk_seed` into `t.buf`, writes `buf[:64]`, which is
  `pk_seed ‖ 0^48`, one SHA-256 block, clears the seed from the buffer, and
  saves the digest's state with `t.save.AppendBinary(t.midstate[:0])`. Both
  type assertions succeed because `*sha256.Digest` has `UnmarshalBinary` and
  `AppendBinary` in its method set (checked by `go_type_set`).

  The saved state has to land in `t.midstate` itself, since every later
  `finish` restores from that array. `wpAppendBinary` gives this: when the
  slice has room for the 108 bytes, the result is `b[0:len(b)+108]`, which for
  `t.midstate[:0]` is the whole array. The result has length 108 and starts
  with the SHA-256 magic, so the `panic` branch is not taken. A loop then
  reads the eight chaining words out of the saved state into `t.chaining`
  with `binary.BigEndian.Uint32` (`wpUint32`); each read is a window of the
  `midstate` array, which the loop gives back unchanged.

  The postcondition is `hasherRep marshaledSha256 t pkSeed`, the hasher
  representation the hash triples take. The proof rests on `ShrincsCode`,
  `Sha256MarshalCode` and the Script proofs' SHA-256 hypotheses.

  Checked claims:
  - `wpNewHasher`: `newHasher(pk)` returns a hasher keyed to `pk_seed` and
    gives the `pk_seed` array back.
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

-- `irename` below names inaccessible Iris hypotheses; the unused-tactic
-- linter cannot see that change and reports it as doing nothing.
set_option linter.unusedTactic false in
/-- `newHasher(pk)` for a 16-byte array holding `pkSeed` returns a hasher keyed
to `pkSeed`: its `w`, `restore` and `save` are one SHA-256 digest, and its
`midstate` holds the marshaled state of a digest that has absorbed
`pkSeed ‖ 0^48`. The array is given back. The chaining words it fills in are
left unspecified. -/
theorem wpNewHasher (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (M : Sha256MarshalCode)
    (pk : Loc) (pkSeed : List UInt8) (dpk : DFrac) :
    {{ (sha256Pkg ∗ pk ↦{dpk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) : IProp GF) }}
      (App (Val (@! newHasher)) (Val #pk))
    {{ (t : Loc), RET #t; pk ↦{dpk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        hasherRep marshaledSha256 t pkSeed }} := by
  have := KS.hash_type; have := KS.digest_type; have := K.node_type; have := K.hasher_type
  have := K.newHasher_unfold; have := K.binaryUnmarshaler_type; have := K.binaryAppender_type
  have := K.lanes_type; have := K.bigEndian_type
  wp_start as Hpk
  ihave %Hpkl := array_len _ _ _ _ $$ Hpk
  have hpk : pkSeed.length = 16 := by simp [ofU8] at Hpkl; omega
  wp_auto
  wp_apply (wpHashNew KS E) as %p ⟨%v, Hp, %Hv⟩
  have hts1 : go.typeSetContains (go.GoType.PointerType Digest.ty)
      encoding.BinaryUnmarshaler.ty = true := by go_type_set
  have hts2 : go.typeSetContains (go.GoType.PointerType Digest.ty)
      encoding.BinaryAppender.ty = true := by go_type_set
  simp only [hts1, ↓reduceIte]
  wp_auto
  simp only [hts2, ↓reduceIte]
  wp_auto
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  set T := «$r0_ptr» with hT
  rw [show (zeroValDef : GoArray w8 640) = array.mk 640 (List.replicate 640 (W8 0)) from rfl,
    show (zeroValDef : GoArray w8 108) = array.mk 108 (List.replicate 108 (W8 0)) from rfl]
  wp_apply wpCopyArrayInto (T.[hasher, go!"buf"]) 640 0 (List.replicate 640 (W8 0)) pk 16
    (ofU8 pkSeed) dpk (List.length_replicate ..) (by simp only [ofU8, List.length_map, hpk])
    (by norm_num) (by norm_num)
    $$ [buf Hpk] as %r ⟨buf, Hpk⟩
  · iframe
  have hB1 : List.take 0 (List.replicate 640 (W8 0)) ++ ofU8 pkSeed ++
      List.drop (0 + 16) (List.replicate 640 (W8 0)) =
      ofU8 pkSeed ++ List.replicate 624 (W8 0) := by
    rw [List.take_zero, List.nil_append, List.drop_replicate]
  rw [hB1, show ((640 : Nat) : Int) = 640 from rfl, show ((16 : Nat) : Int) = 16 from rfl]
  set B := ofU8 pkSeed ++ List.replicate 624 (W8 0) with hB
  have hpk' : (ofU8 pkSeed).length = 16 := by rw [ofU8, List.length_map, hpk]
  have hBl : B.length = 640 := by
    rw [hB, List.length_append, hpk', List.length_replicate]
  have hB64 : (B.drop 0).take (64 - 0) = ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) := by
    rw [List.drop_zero, hB, List.take_append, hpk', List.take_of_length_le (by omega),
      List.take_replicate]
    simp only [ofU8, List.map_append, BtcLean.Shrincs.zeros, BtcLean.Shrincs.replicate,
      List.map_replicate]
    rfl
  have wb := array_window (V := w8) (GF := GF) (T.[hasher, go!"buf"]) 640 0 64 B
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, hB64] at wb
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  icases wb $$ buf with ⟨Hbs, Hbw⟩
  set ii := interface.mk (go.GoType.PointerType Digest.ty) #p with hii
  ihave #Hw := digestWriteSpec KS E ii $$ Hpkg
  ihave Hd : iprop(sha256Digest (GF := GF) ii []) $$ [Hp]
  · iexists p, v; iframe; ipureintro; exact ⟨rfl, Hv⟩
  wp_apply (TxscriptSighash.writeSpec_write ii (sha256Digest (GF := GF) ii) [] _ _ _)
    $$ [Hd Hbs] as ⟨Hd, Hbs⟩
  · iframe Hw Hbs; iframe
  ihave buf := Hbw $$ %_ %(by simp only [ofU8, List.length_map, List.length_append, hpk,
    BtcLean.Shrincs.zeros, BtcLean.Shrincs.replicate, List.length_replicate]) Hbs
  rw [show List.take 0 B ++ ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++ List.drop 64 B = B by
    rw [List.take_zero, List.nil_append, ← hB64]
    simp only [List.drop_zero, Nat.sub_zero, List.take_append_drop]]
  wp_apply wpClearWindow (T.[hasher, go!"buf"]) 640 0 16 B hBl (by omega) (by omega)
    (by norm_num) $$ [buf] as buf
  · iexact buf
  icases Hd with ⟨%q, %d, %Hii, Hq, %Hd⟩
  simp only [hii, GoInterfaceOk.mk.injEq, _root_.true_and] at Hii
  have hpq : p = q := go.intoVal_inj Hii
  subst hpq
  have hnx : 0 ≤ sint.Z d.nx' ∧ sint.Z d.nx' ≤ 64 := by
    have := Hd.1.2.1; omega
  ihave %Hmn := typedPointsto_not_null _ _ _ $$ midstate
  ihave Hms := array_emptySlice (GF := GF) (T.[hasher, go!"midstate"]) 108 (by norm_num) _
    $$ midstate
  icases Hms with ⟨Hsl, Hcap⟩
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  wp_apply wpAppendBinary M KS p d _ [] Hd.2.2 hnx $$ [Hq Hsl Hcap] as %sv ⟨%Hat, Hq, Hs, Hc, Hu⟩
  · iframe
  set L := T.[hasher, go!"midstate"] with hL
  have hsl : slice.slice (slice.mk (arrayIndexRef w8 0 L) (W64 0 - W64 0) (W64 108 - W64 0)) w8
      (W64 0) (W64 ((([] : List w8).length + 108 : Nat) : Int)) =
      slice.mk L (W64 108) (W64 108) := by
    simp only [slice.slice, sliceIndexRef]
    rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0, go.arrayIndexRef_0]
    congr 1
  have hsv : sv = slice.mk L (W64 108) (W64 108) := by
    rw [← hsl]
    exact Hat (show sint.Z (W64 0 - W64 0) + 108 ≤ sint.Z (W64 108 - W64 0) by decide)
  subst hsv
  iclear Hu
  simp only [List.nil_append, _root_.decide_true]
  wp_auto
  have hsp := ownSlice_split_all (V := w8) (GF := GF) (W64 4) (slice.mk L (W64 108) (W64 108))
    (DFrac.own 1) (marshalDigest d)
    ⟨by decide, show sint.Z (W64 4) ≤ sint.Z (W64 108) by decide⟩
  icases hsp.1 $$ Hs with ⟨Hs1, Hs2⟩
  wp_apply wp_bytes_to_string $$ Hs1 as Hs1
  have hmag : (marshalDigest d).take 4 = [115#8, 104#8, 97#8, 3#8] := by
    simp only [marshalDigest, magic256Bytes, List.append_assoc]
    rfl
  simp only [hmag, _root_.decide_true, Bool.not_true]
  wp_auto
  ihave Hs := hsp.2 $$ [Hs1 Hs2]
  · iframe
  ihave midstate := crypto.sha1.array_of_slice_int (V := w8) L 108 ⟨by norm_num, by norm_num⟩
    (marshalDigest d) (DFrac.own 1) (W64 108) Hmn $$ Hs
  iclear Hc
  rename_i idx
  irename : (idx ↦ (zero_val w64 : w64)) => idx
  irename : (midstate_ptr ↦ slice.mk L (W64 108) (W64 108)) => msl
  irename : ("_" ∷ True) => Htrue
  iclear Htrue
  rw [show (zeroValDef : GoArray w32 8) = array.mk 8 (List.replicate 8 (W32 0)) from rfl]
  ihave IH : iprop(∃ (n m : w64) (cw : List w32),
      "i" ∷ i_ptr ↦ n ∗ "idx" ∷ idx ↦ m ∗
      "chaining" ∷ T.[hasher, go!"chaining"] ↦ (array.mk 8 cw : GoArray w32 8) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ 8 ∧ cw.length = 8⌝) $$ [i idx chaining]
  · iexists W64 0, _, _
    iframe
    ipureintro
    exact ⟨by decide, by decide, rfl⟩
  ihave #Hle := bigEndian_global (zero_val _) K.bigEndian_nonnull
  wp_for IH
  by_cases hlt : sint.Z n < sint.Z (W64 8)
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    have hn8 : sint.Z n < 8 := hlt
    set k : Nat := 4 + 4 * (sint.Z n).toNat with hk
    have hk32 : k ≤ 32 := by omega
    have hkw : (W64 4 + W64 4 * n : w64) = W64 (k : Int) := by
      rw [hk]; push_cast; rw [Int.toNat_of_nonneg Hn.1]; word
    have hkz : sint.Z (W64 (k : Int)) = (k : Int) := by
      have : (k : Int) < 2 ^ 63 := by omega
      word
    rw [hkw, ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hkz]; omega,
      by rw [hkz, show sint.Z (W64 108) = (108 : Int) from rfl]; omega, le_refl _⟩)]
    have hsl : slice.slice (slice.mk L (W64 108) (W64 108)) w8 (W64 (k : Int)) (W64 108) =
        slice.mk (arrayIndexRef w8 (k : Int) L) (W64 ((108 : Nat) : Int) - W64 (k : Int))
          (W64 ((108 : Nat) : Int) - W64 (k : Int)) := by
      simp only [slice.slice, sliceIndexRef, hkz]
      rfl
    rw [hsl]
    ihave %HMl := array_len _ _ _ _ $$ midstate
    have hMl : (marshalDigest d).length = 108 := by omega
    have wm := array_window (V := w8) (GF := GF) L 108 k 108 (marshalDigest d) (DFrac.own 1)
      (by omega) le_rfl (by norm_num)
    set X := ((marshalDigest d).drop k).take (108 - k) with hX
    rw [← List.take_append_drop 4 X] at wm
    icases wm $$ midstate with ⟨Hms, Hmw⟩
    wp_auto
    wp_method_call
    wp_auto
    have hXl : X.length = 108 - k := by simp only [hX, List.length_take, List.length_drop]; omega
    wp_apply wpUint32 (GF := GF) (zero_val _) _ (X.take 4) (X.drop 4) (DFrac.own 1)
      (by simp only [List.length_take]; omega) $$ [Hms] as Hms
    · iframe
    ihave midstate := Hmw $$ %(X.take 4 ++ X.drop 4)
      %(by rw [List.take_append_drop]; exact hXl) Hms
    have hM : List.take k (marshalDigest d) ++ (X.take 4 ++ X.drop 4) ++
        List.drop 108 (marshalDigest d) = marshalDigest d := by
      rw [List.take_append_drop 4 X, hX,
        List.take_of_length_le (l := List.drop k (marshalDigest d))
          (by simp only [List.length_drop]; omega),
        List.drop_of_length_le (i := 108) (l := marshalDigest d) (by omega), List.append_nil,
        List.take_append_drop]
    rw [hM]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hn.1, hn8⟩)]
    wp_apply crypto.sha1.wp_store_array_elem_int (t := go.uint32) _ 8 cw (sint.Z n)
      ⟨Hn.1, by omega⟩ _ $$ [chaining] as chaining
    · iexact chaining
    wp_for_post
    have hn1 : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    ihave midstate : iprop(L ↦ (array.mk 108 (marshalDigest d) : GoArray w8 108)) $$ [midstate]
    · iexact midstate
    iframe
    iexists n + W64 1, n, _
    iframe
    ipureintro
    exact ⟨by omega, by omega, by simp [Hn.2.2]⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe
    iexists hasher.mk (interface.ok ii) (interface.ok ii) (interface.ok ii)
      (array.mk 108 (marshalDigest d))
      (array.mk 640 (List.take 0 B ++ List.replicate (16 - 0) (W8 0) ++ List.drop 16 B))
      (array.mk 108 (List.replicate 108 (W8 0))) (array.mk 8 cw) zeroValDef, ii,
      [] ++ ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)
    isplitl [w restore save midstate buf state chaining lanes]
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    isplitl [Hq]
    · iexists p, d
      iframe
      ipureintro; exact ⟨rfl, Hd⟩
    ipureintro
    exact ⟨⟨d, by simpa using Hd, rfl⟩, hpk⟩

end
end ShrincsGo
end Perennial
