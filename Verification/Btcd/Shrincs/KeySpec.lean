import Shrincs.KeyMaterial

/-!
  # The fields of a SHRINCS key pair

  The serialized key determines the secret, public key and prescribed
  tree. It leaves the top-layer cache out of the encoding.

  Checked claims:
  * `shrincsKeygen_valid` identifies the three seed windows and both roots.
  * `shrincsKeygen_invalid` and `shrincsKeygen_ok` characterize the layouts.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- A byte equals the constant `k`, for `k < 256`, exactly when its natural
number is `k`. -/
theorem w8_eq_iff_toNat (sh : w8) (k : Nat) (hk : k < 256) :
    sh = W8 (k : Int) ↔ sh.toNat = k := by
  constructor
  · rintro rfl; simp only [W8, BitVec.toNat_ofInt]; omega
  · intro h; apply BitVec.eq_of_toNat_eq; simp only [W8, BitVec.toNat_ofInt, h]; omega

/-- For a structure that is neither unbalanced nor balanced of depth at most
32, the spec's `shrincsKeygen` fails with `invalidFxmssStructure` on every
seed. -/
theorem shrincsKeygen_invalid (sd : List UInt8) (sh dp : w8)
    (hv : ¬(sh = W8 0 ∨ (sh = W8 1 ∧ dp.toNat ≤ 32))) :
    BtcLean.Shrincs.shrincsKeygen sd (toU8 [sh, dp]) = .error .invalidFxmssStructure := by
  rw [show (W8 0 : w8) = W8 ((0 : Nat) : Int) from rfl,
    show (W8 1 : w8) = W8 ((1 : Nat) : Int) from rfl,
    w8_eq_iff_toNat sh 0 (by norm_num), w8_eq_iff_toNat sh 1 (by norm_num)] at hv
  simp only [BtcLean.Shrincs.shrincsKeygen, toU8, List.map, UInt8.toNat_ofBitVec,
    BtcLean.Shrincs.fxmssShapeUnbalanced, BtcLean.Shrincs.fxmssShapeBalanced,
    BtcLean.Shrincs.bxmssMaxDepth]
  split_ifs <;> first | rfl | omega

section
variable [GooseExts]

/-- A prescribed private key with the serialized secret and public fields
and the supplied top-layer cache state. -/
noncomputable def privateKeyOf (seckey pubkey : List UInt8) (st : Structure)
    (once : sync.Once) (leaves : GoSlice) : PrivateKey :=
  privateKeyMk (BtcLean.Shrincs.slice seckey 0 16) (BtcLean.Shrincs.slice seckey 16 32)
    (BtcLean.Shrincs.slice pubkey 0 16) (BtcLean.Shrincs.slice pubkey 16 32)
    (BtcLean.Shrincs.slice pubkey 32 48) st once leaves

/-- For a 48-byte seed and a structure that is unbalanced or balanced of depth
at most 32, the spec's `shrincsKeygen` returns a key pair, and the Go private
key that holds it has the seed's three 16-byte windows as `skSeed`, `skPRF` and
`pkSeed`, the layer-4 XMSS root as `slRoot`, and the FXMSS root as `sfRoot`. -/
theorem shrincsKeygen_valid (sd : List UInt8) (hsd : sd.length = 48) (st : Structure)
    (hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 32)) :
    ∃ seckey pubkey,
      BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) = .ok (seckey, pubkey) ∧
      ∀ once leaves, privateKeyOf seckey pubkey st once leaves =
        privateKeyMk (BtcLean.Shrincs.slice sd 0 16) (BtcLean.Shrincs.slice sd 16 32)
          (BtcLean.Shrincs.slice sd 32 48)
          (BtcLean.Shrincs.xmssNode (BtcLean.Shrincs.slice sd 0 16) 0 9
            (BtcLean.Shrincs.slice sd 32 48) 4 0)
          (BtcLean.Shrincs.fxmssNode (BtcLean.Shrincs.slice sd 0 16) 0 255
            (BtcLean.Shrincs.slice sd 32 48) (decide (st.Shape' = W8 1)) st.Depth'.toNat)
          st once leaves := by
  have e1 := w8_eq_iff_toNat st.Shape' 1 (by norm_num)
  have e0 := w8_eq_iff_toNat st.Shape' 0 (by norm_num)
  simp only [Nat.cast_one, Nat.cast_zero] at e0 e1
  have hv' : st.Shape'.toNat = 0 ∨ (st.Shape'.toNat = 1 ∧ st.Depth'.toNat ≤ 32) := by
    rw [← e0, ← e1]; exact hv
  have hb : decide (st.Shape' = W8 1) = decide (st.Shape'.toNat = 1) :=
    _root_.decide_eq_decide.mpr e1
  have hl : ∀ a b, b ≤ 48 → (BtcLean.Shrincs.slice sd a b).length = b - a := fun a b hb =>
    BtcLean.Shrincs.slice_length (by omega)
  set s0 := BtcLean.Shrincs.slice sd 0 16 with hs0
  set s1 := BtcLean.Shrincs.slice sd 16 32 with hs1
  set s2 := BtcLean.Shrincs.slice sd 32 48 with hs2
  set X := BtcLean.Shrincs.xmssNode s0 0 9 s2 4 0 with hX
  set F := BtcLean.Shrincs.fxmssNode s0 0 255 s2 (decide (st.Shape' = W8 1)) st.Depth'.toNat
    with hF
  have l0 : s0.length = 16 := hl 0 16 (by norm_num)
  have l1 : s1.length = 16 := hl 16 32 (by norm_num)
  have l2 : s2.length = 16 := hl 32 48 le_rfl
  have lX : X.length = 16 := BtcLean.Shrincs.xmssNode_length ..
  have lF : F.length = 16 := BtcLean.Shrincs.fxmssNode_length ..
  refine ⟨s0 ++ s1 ++ s2 ++ X ++ toU8 [st.Shape', st.Depth'] ++ F, s2 ++ X ++ F, ?_, ?_⟩
  · simp only [BtcLean.Shrincs.shrincsKeygen, toU8, List.map, UInt8.toNat_ofBitVec,
      BtcLean.Shrincs.fxmssShapeUnbalanced, BtcLean.Shrincs.fxmssShapeBalanced,
      BtcLean.Shrincs.bxmssMaxDepth, BtcLean.Shrincs.sphxXmssHeight,
      BtcLean.Shrincs.sphxLayerCount, BtcLean.Shrincs.fxmssHeight, hF, hb]
    split_ifs <;> first | omega | rfl
  · intro once leaves
    simp only [privateKeyOf]
    rw [BtcLean.Shrincs.slice_eq_of_eq_append (a := []) (m := s0) (i := 0) (j := 16)
        (b := s1 ++ s2 ++ X ++ toU8 [st.Shape', st.Depth'] ++ F) (by simp) rfl (by omega),
      BtcLean.Shrincs.slice_eq_of_eq_append (a := s0) (m := s1) (i := 16) (j := 32)
        (b := s2 ++ X ++ toU8 [st.Shape', st.Depth'] ++ F) (by simp) l0 (by omega),
      BtcLean.Shrincs.slice_eq_of_eq_append (a := []) (m := s2) (b := X ++ F) (i := 0) (j := 16)
        (by simp) rfl (by omega),
      BtcLean.Shrincs.slice_eq_of_eq_append (a := s2) (m := X) (b := F) (i := 16) (j := 32) rfl l2
        (by omega),
      BtcLean.Shrincs.slice_eq_of_eq_append (a := s2 ++ X) (m := F) (b := []) (i := 32) (j := 48)
        (by simp) (by simp [l2, lX]) (by omega)]

/-- A secret key the spec's `shrincsKeygen` returns for a 48-byte seed and
the structure bytes of `st` comes from a valid structure, is laid out as
`skSeed ‖ skPRF ‖ pkSeed ‖ slRoot ‖ shape ‖ depth ‖ sfRoot` with 16-byte
fields, and the Go private key `privateKeyOf` builds from the pair holds those
fields. The public key is 48 bytes long. -/
theorem shrincsKeygen_ok (sd : List UInt8) (hsd : sd.length = 48) (st : Structure)
    {seckey pubkey : List UInt8}
    (hk : BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) = .ok (seckey, pubkey)) :
    (st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 32)) ∧ pubkey.length = 48 ∧
    ∃ skSeed skPrf pkSeed slRoot sfRoot : List UInt8,
      skSeed.length = 16 ∧ skPrf.length = 16 ∧ pkSeed.length = 16 ∧ slRoot.length = 16 ∧
      sfRoot.length = 16 ∧
      seckey = skSeed ++ skPrf ++ pkSeed ++ slRoot ++ toU8 [st.Shape', st.Depth'] ++ sfRoot ∧
      skSeed = BtcLean.Shrincs.slice sd 0 16 ∧ pkSeed = BtcLean.Shrincs.slice sd 32 48 ∧
      pubkey = pkSeed ++ slRoot ++ sfRoot ∧
      ∀ once leaves, privateKeyOf seckey pubkey st once leaves =
        privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves := by
  have hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 32) := by
    by_contra hv
    rw [shrincsKeygen_invalid sd _ _ hv] at hk
    cases hk
  obtain ⟨sec', pub', hk', hpk⟩ := shrincsKeygen_valid sd hsd st hv
  rw [hk] at hk'
  cases hk'
  have hl : ∀ a b, b ≤ 48 → (BtcLean.Shrincs.slice sd a b).length = b - a := fun a b hb =>
    BtcLean.Shrincs.slice_length (by omega)
  have l0 : (BtcLean.Shrincs.slice sd 0 16).length = 16 := hl 0 16 (by norm_num)
  have l1 : (BtcLean.Shrincs.slice sd 16 32).length = 16 := hl 16 32 (by norm_num)
  have l2 : (BtcLean.Shrincs.slice sd 32 48).length = 16 := hl 32 48 le_rfl
  have lX := BtcLean.Shrincs.xmssNode_length (BtcLean.Shrincs.slice sd 0 16) 0 9
    (BtcLean.Shrincs.slice sd 32 48) 4 0
  have lF := BtcLean.Shrincs.fxmssNode_length (BtcLean.Shrincs.slice sd 0 16) 0 255
    (BtcLean.Shrincs.slice sd 32 48) (decide (st.Shape' = W8 1)) st.Depth'.toNat
  have e1 := w8_eq_iff_toNat st.Shape' 1 (by norm_num)
  have e0 := w8_eq_iff_toNat st.Shape' 0 (by norm_num)
  simp only [Nat.cast_one, Nat.cast_zero] at e0 e1
  have hb : decide (st.Shape' = W8 1) = decide (st.Shape'.toNat = 1) :=
    _root_.decide_eq_decide.mpr e1
  have hv' : st.Shape'.toNat = 0 ∨ (st.Shape'.toNat = 1 ∧ st.Depth'.toNat ≤ 32) := by
    rw [← e0, ← e1]; exact hv
  have n1 : ¬(st.Shape'.toNat ≠ 0 ∧ st.Shape'.toNat ≠ 1) := by omega
  have n2 : ¬(st.Shape'.toNat = 1 ∧ st.Depth'.toNat > 32) := by omega
  have hk2 := hk
  simp only [BtcLean.Shrincs.shrincsKeygen, toU8, List.map, UInt8.toNat_ofBitVec,
    BtcLean.Shrincs.fxmssShapeUnbalanced, BtcLean.Shrincs.fxmssShapeBalanced,
    BtcLean.Shrincs.bxmssMaxDepth, BtcLean.Shrincs.sphxXmssHeight,
    BtcLean.Shrincs.sphxLayerCount, BtcLean.Shrincs.fxmssHeight, n1, n2, ↓reduceIte] at hk2
  obtain ⟨hsec, hpub⟩ := Prod.mk.inj (Except.ok.inj hk2)
  refine ⟨hv, ?_, _, _, _, _, _, l0, l1, l2, lX, lF, ?_, rfl, rfl, ?_, hpk⟩
  · rw [← hpub]; simp [l2, lX, BtcLean.Shrincs.fxmssNode_length]
  · rw [← hsec, hb]; rfl
  · rw [← hpub, hb]

end
end ShrincsGo
end Perennial
