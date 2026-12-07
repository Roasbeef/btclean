import BtcLean.Crypto.Shrincs.AddressRange.Trees
import BtcLean.Crypto.Shrincs.Scheme
/-!
  # Address ranges: SLH-DSA and the top-level functions

  The oracle twins (see `AddressRange/Wots.lean`) of SLH-DSA signing and
  verification and of `shrincsKeygen`, `shrincsSign` and `shrincsVerify`,
  with the headline theorems: each top-level function returns the same
  result when the tweaked hash and `H_grind` are replaced by any oracles that
  agree with them on in-range addresses. So the result of each function
  depends on its tweaked hashes only at in-range addresses, on which
  `Address.toBytes_injective` holds. That the `With` twins replace every
  addressed hash call with an oracle call is checked by reading them, not
  proved (see `AddressRange/Wots.lean`).

  The message hashes and randomizer PRFs (`hMsgSl`, `hMsgSf`, `prfMsgSl`,
  `prfMsgSf`) take no address and are outside the claim. The stateful leaf
  height and index they encode in one and eight bytes fit those widths: on
  the signing side by `shrincsSfLeafSelect_leaf_lt`, and on the verifying
  side because the height is the indicator byte and the index is read from
  at most 8 bytes (`fromBytesBE_slice_leafIndexSize_lt`).

  The hypotheses are the ones the scheme provides:

  - Key generation needs none. It checks the structure itself (shape 0 or 1,
    a balanced depth of at most 64) and returns `InvalidFxmssStructure`
    otherwise, and a structure byte bounds the depth below `2 ^ 8`.
  - Signing needs the state counter, when there is one, to be below
    `2 ^ 64`, the reference's documented range.
    `shrincsSfLeafSelect_counter_overflow` shows why the bound is there, in
    the one case where it matters, a balanced structure of depth 64: there
    the counter `2 ^ 64` selects the leaf `(2 ^ 64, 191)`, and that leaf's
    chain-0 WOTS+C secret-derivation address is out of range and encodes as
    the one of leaf `(0, 191)`. In the Python reference, `to_bytes(8)` would
    raise `OverflowError` there; that is a statement about the Python, not
    checked here.
  - Verification needs none. A stateful indicator byte is below 255, and the
    leaf index is read from at most 8 bytes, so it is below `2 ^ 64`; the
    stateless path takes its indexes modulo their ranges.

  Checked claims:
  - `shrincsKeygenWith_eq_shrincsKeygen`: the result of key generation
    depends on the tweaked hash only at in-range addresses.
  - `shrincsSignWith_eq_shrincsSign`: with a counter below `2 ^ 64`, the
    result of signing depends on the tweaked hash and `H_grind` only at
    in-range addresses.
  - `shrincsVerifyWith_eq_shrincsVerify`: on every input, the result of
    verification depends on the tweaked hash and `H_grind` only at in-range
    addresses.
  - `shrincsSfLeafSelect_leaf_lt`: a selected stateful leaf has a height
    below `2 ^ 8` and an index below `2 ^ 64`.
  - `shrincsSfLeafSelect_counter_overflow`: in a balanced structure of depth
    64, the counter `2 ^ 64` selects a leaf whose chain-0 WOTS+C
    secret-derivation address is out of range and encodes as leaf 0's.
-/

namespace BtcLean.Shrincs

/-! ## SLH-DSA -/

/-- `slhDsaSign` with the tweaked hash `T` in place of the FORS and hypertree
hashes. -/
def slhDsaSignWith (T : TweakOracle) (message ctx skSeed skPrf pkSeed slRoot : List UInt8)
    (optRand : Option (List UInt8)) : List UInt8 :=
  let contextualizedMsg := contextPrefix ctx ++ message
  let optRand := optRand.getD pkSeed
  let r := prfMsgSl skPrf optRand contextualizedMsg
  let (forsDigest, treeIndex, leafIndex) := slhDsaDigestMessage r pkSeed slRoot contextualizedMsg
  let forsSignature := forsSignWith T forsDigest skSeed pkSeed 0 treeIndex leafIndex
  let forsPubkey := forsPubkeyFromSigWith T forsSignature forsDigest pkSeed 0 treeIndex leafIndex
  let hypertreeSignature := hypertreeSignWith T forsPubkey skSeed pkSeed treeIndex leafIndex
  r ++ forsSignature ++ hypertreeSignature

/-- `slhDsaVerify` with the tweaked hash `T` in place of the FORS and
hypertree hashes. -/
def slhDsaVerifyWith (T : TweakOracle) (message signature ctx pkSeed slRoot : List UInt8) :
    Bool :=
  let contextualizedMsg := contextPrefix ctx ++ message
  if signature.length ≠ sphxSignatureSize then false
  else
    let r := slice signature 0 16
    let forsSignature := slice signature 16 (16 + forsSignatureSize)
    let hypertreeSignature := slice signature (16 + forsSignatureSize) sphxSignatureSize
    let (forsDigest, treeIndex, leafIndex) :=
      slhDsaDigestMessage r pkSeed slRoot contextualizedMsg
    let forsPubkey := forsPubkeyFromSigWith T forsSignature forsDigest pkSeed 0 treeIndex leafIndex
    hypertreeVerifyWith T forsPubkey hypertreeSignature pkSeed treeIndex leafIndex slRoot

/-- With `tweak` as the oracle, `slhDsaSignWith` is `slhDsaSign`. -/
theorem slhDsaSignWith_tweak (message ctx skSeed skPrf pkSeed slRoot : List UInt8)
    (optRand : Option (List UInt8)) :
    slhDsaSignWith tweak message ctx skSeed skPrf pkSeed slRoot optRand =
      slhDsaSign message ctx skSeed skPrf pkSeed slRoot optRand := by
  simp only [slhDsaSignWith, slhDsaSign, forsSignWith_tweak, forsPubkeyFromSigWith_tweak,
    hypertreeSignWith_tweak]

/-- With `tweak` as the oracle, `slhDsaVerifyWith` is `slhDsaVerify`. -/
theorem slhDsaVerifyWith_tweak (message signature ctx pkSeed slRoot : List UInt8) :
    slhDsaVerifyWith tweak message signature ctx pkSeed slRoot =
      slhDsaVerify message signature ctx pkSeed slRoot := by
  simp only [slhDsaVerifyWith, slhDsaVerify, forsPubkeyFromSigWith_tweak,
    hypertreeVerifyWith_tweak]

/-- The tree and leaf indexes of an SLH-DSA digest are below `2 ^ 64` and
`2 ^ 9`. -/
theorem slhDsaDigestMessage_bounds {r pkSeed slRoot message forsDigest : List UInt8}
    {treeIndex leafIndex : Nat}
    (h : slhDsaDigestMessage r pkSeed slRoot message = (forsDigest, treeIndex, leafIndex)) :
    treeIndex < 2 ^ 64 ∧ leafIndex < 2 ^ sphxXmssHeight ∧ leafIndex < 2 ^ 32 := by
  obtain ⟨ht, hl⟩ := slhDsaDigestMessage_lt h
  simp only [sphxTreeIndexBits, sphxXmssHeight, sphxLayerCount] at ht hl ⊢
  omega

/-- SLH-DSA signing gives the same signature under two tweaked-hash oracles
that agree on in-range addresses. -/
theorem slhDsaSignWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (message ctx skSeed skPrf pkSeed slRoot : List UInt8) (optRand : Option (List UInt8)) :
    slhDsaSignWith T message ctx skSeed skPrf pkSeed slRoot optRand =
      slhDsaSignWith T' message ctx skSeed skPrf pkSeed slRoot optRand := by
  unfold slhDsaSignWith
  dsimp only
  generalize hD : slhDsaDigestMessage _ pkSeed slRoot _ = D
  obtain ⟨forsDigest, treeIndex, leafIndex⟩ := D
  obtain ⟨ht, hl, hl32⟩ := slhDsaDigestMessage_bounds hD
  dsimp only
  rw [forsSignWith_congr hT _ _ _ (by omega) ht hl32,
    forsPubkeyFromSigWith_congr hT _ _ _ (by omega) ht hl32, hypertreeSignWith_congr hT _ _ _ ht hl]

/-- SLH-DSA verification gives the same answer under two tweaked-hash oracles
that agree on in-range addresses. -/
theorem slhDsaVerifyWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (message signature ctx pkSeed slRoot : List UInt8) :
    slhDsaVerifyWith T message signature ctx pkSeed slRoot =
      slhDsaVerifyWith T' message signature ctx pkSeed slRoot := by
  unfold slhDsaVerifyWith
  dsimp only
  split
  · rfl
  generalize hD : slhDsaDigestMessage _ pkSeed slRoot _ = D
  obtain ⟨forsDigest, treeIndex, leafIndex⟩ := D
  obtain ⟨ht, -, hl32⟩ := slhDsaDigestMessage_bounds hD
  dsimp only
  rw [forsPubkeyFromSigWith_congr hT _ _ _ (by omega) ht hl32,
    hypertreeVerifyWith_congr hT _ _ _ ht hl32]

/-! ## Key generation -/

/-- `shrincsKeygen` with the tweaked hash `T` in place of the XMSS and FXMSS
hashes. -/
def shrincsKeygenWith (T : TweakOracle) (seed sfStructure : List UInt8) :
    Except ShrincsError (List UInt8 × List UInt8) :=
  match sfStructure with
  | [treeShape, treeDepth] =>
    if treeShape.toNat ≠ fxmssShapeUnbalanced ∧ treeShape.toNat ≠ fxmssShapeBalanced then
      .error .invalidFxmssStructure
    else
      let treeBalanced := treeShape.toNat = fxmssShapeBalanced
      if treeBalanced ∧ treeDepth.toNat > bxmssMaxDepth then .error .invalidFxmssStructure
      else
        let skSeed := slice seed 0 16
        let skPrf := slice seed 16 32
        let pkSeed := slice seed 32 48
        let slRoot := xmssNodeWith T skSeed 0 sphxXmssHeight pkSeed (sphxLayerCount - 1) 0
        let sfRoot := fxmssNodeWith T skSeed 0 fxmssHeight pkSeed treeBalanced treeDepth.toNat
        .ok (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ sfStructure ++ sfRoot,
          pkSeed ++ slRoot ++ sfRoot)
  | _ => .error .invalidFxmssStructure

/-- With `tweak` as the oracle, `shrincsKeygenWith` is `shrincsKeygen`. -/
theorem shrincsKeygenWith_tweak (seed sfStructure : List UInt8) :
    shrincsKeygenWith tweak seed sfStructure = shrincsKeygen seed sfStructure := by
  unfold shrincsKeygenWith shrincsKeygen
  simp only [xmssNodeWith_tweak, fxmssNodeWith_tweak]
  rcases sfStructure with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> rfl

/-- The root of a valid FXMSS structure, `(0, FXMSS_HEIGHT)`, is within the
FXMSS bounds. -/
theorem fxmssNodeBound_root {treeShape treeDepth : UInt8}
    (hbal : ¬(treeShape.toNat = fxmssShapeBalanced ∧ treeDepth.toNat > bxmssMaxDepth)) :
    FxmssNodeBound (decide (treeShape.toNat = fxmssShapeBalanced)) treeDepth.toNat 0
      fxmssHeight := by
  have hd := treeDepth.toNat_lt
  refine ⟨le_rfl, by simp [fxmssHeight], hd, fun hb => ⟨?_, by simp [fxmssHeight]⟩,
    fun _ => by omega⟩
  simp only [decide_eq_true_eq] at hb
  omega

/-- Key generation gives the same keys under two tweaked-hash oracles that
agree on in-range addresses, for every seed and structure. -/
theorem shrincsKeygenWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (seed sfStructure : List UInt8) :
    shrincsKeygenWith T seed sfStructure = shrincsKeygenWith T' seed sfStructure := by
  unfold shrincsKeygenWith
  match sfStructure with
  | [treeShape, treeDepth] =>
    dsimp only
    split
    · rfl
    split
    · rfl
    rename_i hbal
    rw [xmssNodeWith_congr hT _ _ (by decide) (by decide) (by decide),
      fxmssNodeWith_congr hT _ _ (fxmssNodeBound_root hbal)]
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ :: _ => rfl

/-- The result of key generation depends on the tweaked hash only at in-range
addresses: with any oracle that agrees with the scheme's tweaked hash at every
in-range address in its place, it returns the same result, for every seed and
structure. -/
theorem shrincsKeygenWith_eq_shrincsKeygen {T : TweakOracle} (hT : TweakAgree T tweak)
    (seed sfStructure : List UInt8) :
    shrincsKeygenWith T seed sfStructure = shrincsKeygen seed sfStructure := by
  rw [shrincsKeygenWith_congr hT, shrincsKeygenWith_tweak]

/-! ## Signing -/

/-- `shrincsSign` with the tweaked hash `T` and the grinding oracle `G` in
place of the scheme's hashes. -/
def shrincsSignWith (T : TweakOracle) (G : GrindOracle) (message ctx shrincsSeckey : List UInt8)
    (stateCtr : Option Nat) (optRand : Option (List UInt8)) : Except ShrincsError (List UInt8) :=
  let skSeed := slice shrincsSeckey 0 16
  let skPrf := slice shrincsSeckey 16 32
  let pkSeed := slice shrincsSeckey 32 48
  let slRoot := slice shrincsSeckey 48 64
  let sfStructure := slice shrincsSeckey 64 66
  let sfRoot := slice shrincsSeckey 66 82
  match sfStructure with
  | [treeShape, treeDepth] =>
    if treeShape.toNat ≠ fxmssShapeUnbalanced ∧ treeShape.toNat ≠ fxmssShapeBalanced then
      .error .invalidFxmssStructure
    else
      let treeBalanced := treeShape.toNat = fxmssShapeBalanced
      if treeBalanced ∧ treeDepth.toNat > bxmssMaxDepth then .error .invalidFxmssStructure
      else
        match shrincsSfLeafSelect sfStructure stateCtr with
        | none =>
          .ok (toBytesBE 1 fxmssHeight
            ++ slhDsaSignWith T (sfRoot ++ message) ctx skSeed skPrf pkSeed slRoot optRand)
        | some (leafIndex, leafHeight) => do
          let boundMessage := contextPrefix ctx ++ slRoot ++ message
          let r := prfMsgSf skPrf pkSeed leafHeight leafIndex boundMessage
          let messageDigest := hMsgSf r pkSeed sfRoot leafHeight leafIndex boundMessage
          let fxmssSignature ← fxmssSignWith T G messageDigest skSeed leafIndex leafHeight pkSeed
            treeBalanced treeDepth.toNat
          let leafDepth := fxmssHeight - leafHeight
          let leafIndexBytes := toBytesBE (leafIndexSize leafDepth) leafIndex
          return toBytesBE 1 leafHeight ++ r ++ leafIndexBytes ++ fxmssSignature
  | _ => .error .invalidFxmssStructure

/-- With `tweak` and `hGrind` as the oracles, `shrincsSignWith` is
`shrincsSign`. -/
theorem shrincsSignWith_tweak (message ctx shrincsSeckey : List UInt8) (stateCtr : Option Nat)
    (optRand : Option (List UInt8)) :
    shrincsSignWith tweak hGrind message ctx shrincsSeckey stateCtr optRand =
      shrincsSign message ctx shrincsSeckey stateCtr optRand := by
  unfold shrincsSignWith shrincsSign
  simp only [slhDsaSignWith_tweak, fxmssSignWith_tweak]
  generalize slice shrincsSeckey 64 66 = sfStructure
  rcases sfStructure with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> rfl

/-- Signing with a counter (if any) below `2 ^ 64` gives the same result under
two tweaked-hash oracles and two grinding oracles that agree on in-range
addresses, for every secret key, message and context. -/
theorem shrincsSignWith_congr {T T' : TweakOracle} {G G' : GrindOracle} (hT : TweakAgree T T')
    (hG : GrindAgree G G') (message ctx shrincsSeckey : List UInt8) {stateCtr : Option Nat}
    (optRand : Option (List UInt8)) (hctr : ∀ c, stateCtr = some c → c < 2 ^ 64) :
    shrincsSignWith T G message ctx shrincsSeckey stateCtr optRand =
      shrincsSignWith T' G' message ctx shrincsSeckey stateCtr optRand := by
  unfold shrincsSignWith
  dsimp only
  generalize slice shrincsSeckey 64 66 = sfStructure
  match sfStructure with
  | [treeShape, treeDepth] =>
    dsimp only
    split
    · rfl
    rename_i hshape
    split
    · rfl
    rename_i hbal
    cases hsel : shrincsSfLeafSelect [treeShape, treeDepth] stateCtr with
    | none => dsimp only; rw [slhDsaSignWith_congr hT]
    | some p =>
      obtain ⟨leafIndex, leafHeight⟩ := p
      obtain ⟨c, rfl⟩ : ∃ c, stateCtr = some c := by
        cases stateCtr with
        | none => simp [shrincsSfLeafSelect] at hsel
        | some c => exact ⟨c, rfl⟩
      have hd := treeDepth.toNat_lt
      obtain ⟨hh, hdepth, hshape', -, hidxL, -⟩ :=
        shrincsSfLeafSelect_eq_some (by omega) (fun h => by omega) (hctr c rfl) hsel
      dsimp only
      rw [fxmssSignWith_congr hT hG _ _ _ ⟨hh.le, hdepth, hd,
        fun hb => ⟨by simp only [decide_eq_true_eq] at hb; omega, hidxL⟩,
        fun hb => by simp only [decide_eq_false_iff_not] at hb; omega⟩]
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ :: _ => rfl

/-- For a valid structure and a counter below `2 ^ 64`, the leaf height and
index that `shrincsSfLeafSelect` selects, which `shrincsSign` encodes in one
and eight bytes for `prfMsgSf` and `hMsgSf`, fit those widths: the height is
below `2 ^ 8` and the index below `2 ^ 64`. -/
theorem shrincsSfLeafSelect_leaf_lt {treeShape treeDepth : UInt8}
    {stateCtr leafIndex leafHeight : Nat}
    (hshape : treeShape.toNat = fxmssShapeUnbalanced ∨ treeShape.toNat = fxmssShapeBalanced)
    (hbal : treeShape.toNat = fxmssShapeBalanced → treeDepth.toNat ≤ bxmssMaxDepth)
    (hctr : stateCtr < 2 ^ 64)
    (h : shrincsSfLeafSelect [treeShape, treeDepth] (some stateCtr) =
      some (leafIndex, leafHeight)) :
    leafHeight < 2 ^ 8 ∧ leafIndex < 2 ^ 64 := by
  obtain ⟨hh, -, -, -, -, hi⟩ := shrincsSfLeafSelect_eq_some hshape hbal hctr h
  simp only [fxmssHeight] at hh
  exact ⟨by omega, hi⟩

/-- The result of signing depends on the tweaked hash and `H_grind` only at
in-range addresses: with a counter (if any) below `2 ^ 64`, and with any oracles
that agree with the scheme's tweaked hash and `H_grind` at every in-range
address in their place, it returns the same result, for every secret key,
message, context and randomizer. -/
theorem shrincsSignWith_eq_shrincsSign {T : TweakOracle} {G : GrindOracle}
    (hT : TweakAgree T tweak) (hG : GrindAgree G hGrind) (message ctx shrincsSeckey : List UInt8)
    {stateCtr : Option Nat} (optRand : Option (List UInt8))
    (hctr : ∀ c, stateCtr = some c → c < 2 ^ 64) :
    shrincsSignWith T G message ctx shrincsSeckey stateCtr optRand =
      shrincsSign message ctx shrincsSeckey stateCtr optRand := by
  rw [shrincsSignWith_congr hT hG _ _ _ _ hctr, shrincsSignWith_tweak]

/-- In a balanced structure of depth 64 the counter `2 ^ 64` selects the leaf
`(2 ^ 64, 191)`; that leaf's chain-0 WOTS+C secret-derivation address is out
of range and encodes as the one of leaf `(0, 191)`. -/
theorem shrincsSfLeafSelect_counter_overflow :
    shrincsSfLeafSelect [1, 64] (some (2 ^ 64)) = some (2 ^ 64, 191) ∧
      ¬(Address.wotsCPrf 191 (2 ^ 64) true 64 0).InRange ∧
      (Address.wotsCPrf 191 (2 ^ 64) true 64 0).toBytes =
        (Address.wotsCPrf 191 0 true 64 0).toBytes := by
  refine ⟨rfl, by simp [Address.InRange], by decide⟩

/-! ## Verification -/

/-- `shrincsVerifyStateful` with the tweaked hash `T` and the grinding oracle
`G` in place of the scheme's hashes. -/
def shrincsVerifyStatefulWith (T : TweakOracle) (G : GrindOracle)
    (message signature ctx pkSeed slRoot sfRoot : List UInt8) (leafHeight : Nat) : Bool :=
  if ¬(shrincsSfSignatureSizeMin ≤ signature.length ∧
      signature.length ≤ shrincsSfSignatureSizeMax) then false
  else
    let r := slice signature 1 17
    let leafDepth := fxmssHeight - leafHeight
    let size := leafIndexSize leafDepth
    let leafIndex := fromBytesBE (slice signature 17 (17 + size))
    if leafDepth < fxmssIndexBits ∧ leafIndex ≥ 2 ^ leafDepth then false
    else
      let fxmssSignature := signature.drop (17 + size)
      if fxmssSignature.length ≠ 2 + wotsCChainsSize + leafDepth * 16 then false
      else
        let boundMessage := contextPrefix ctx ++ slRoot ++ message
        let messageDigest := hMsgSf r pkSeed sfRoot leafHeight leafIndex boundMessage
        match fxmssPubkeyFromSigWith T G leafIndex leafHeight fxmssSignature messageDigest
            pkSeed with
        | none => false
        | some root => root == sfRoot

/-- `shrincsVerify` with the tweaked hash `T` and the grinding oracle `G` in
place of the scheme's hashes. -/
def shrincsVerifyWith (T : TweakOracle) (G : GrindOracle)
    (message signature ctx shrincsPubkey : List UInt8) : Bool :=
  if shrincsPubkey.length ≠ 48 then false
  else if ctx.length > 255 then false
  else
    let pkSeed := slice shrincsPubkey 0 16
    let slRoot := slice shrincsPubkey 16 32
    let sfRoot := slice shrincsPubkey 32 48
    match signature with
    | [] => false
    | indicator :: rest =>
      if indicator.toNat = fxmssHeight then
        slhDsaVerifyWith T (sfRoot ++ message) rest ctx pkSeed slRoot
      else
        shrincsVerifyStatefulWith T G message signature ctx pkSeed slRoot sfRoot indicator.toNat

/-- With `tweak` and `hGrind` as the oracles, `shrincsVerifyStatefulWith` is
`shrincsVerifyStateful`. -/
theorem shrincsVerifyStatefulWith_tweak (message signature ctx pkSeed slRoot sfRoot : List UInt8)
    (leafHeight : Nat) :
    shrincsVerifyStatefulWith tweak hGrind message signature ctx pkSeed slRoot sfRoot leafHeight =
      shrincsVerifyStateful message signature ctx pkSeed slRoot sfRoot leafHeight := by
  unfold shrincsVerifyStatefulWith shrincsVerifyStateful
  simp only [fxmssPubkeyFromSigWith_tweak]
  generalize fxmssPubkeyFromSig (fromBytesBE (slice signature 17
    (17 + leafIndexSize (fxmssHeight - leafHeight)))) leafHeight
    (List.drop (17 + leafIndexSize (fxmssHeight - leafHeight)) signature)
    (hMsgSf (slice signature 1 17) pkSeed sfRoot leafHeight
      (fromBytesBE (slice signature 17 (17 + leafIndexSize (fxmssHeight - leafHeight))))
      (contextPrefix ctx ++ slRoot ++ message)) pkSeed = o
  cases o <;> rfl

/-- With `tweak` and `hGrind` as the oracles, `shrincsVerifyWith` is
`shrincsVerify`. -/
theorem shrincsVerifyWith_tweak (message signature ctx shrincsPubkey : List UInt8) :
    shrincsVerifyWith tweak hGrind message signature ctx shrincsPubkey =
      shrincsVerify message signature ctx shrincsPubkey := by
  unfold shrincsVerifyWith shrincsVerify
  simp only [slhDsaVerifyWith_tweak, shrincsVerifyStatefulWith_tweak]
  cases signature <;> rfl

/-- The leaf index a stateful signature carries, read from at most 8 bytes, is
below `2 ^ 64`. -/
theorem fromBytesBE_slice_leafIndexSize_lt (signature : List UInt8) (leafDepth : Nat) :
    fromBytesBE (slice signature 17 (17 + leafIndexSize leafDepth)) < 2 ^ 64 := by
  have hsize : leafIndexSize leafDepth ≤ 8 := by
    simp only [leafIndexSize, ceilDiv, fxmssIndexBits]; omega
  have hlen : (slice signature 17 (17 + leafIndexSize leafDepth)).length ≤ 8 := by
    simp only [slice, List.length_take]; omega
  calc fromBytesBE (slice signature 17 (17 + leafIndexSize leafDepth))
      < 256 ^ (slice signature 17 (17 + leafIndexSize leafDepth)).length := fromBytesBE_lt _
    _ ≤ 256 ^ 8 := Nat.pow_le_pow_right (by omega) hlen
    _ = 2 ^ 64 := by norm_num

/-- The stateful branch of verification, at a leaf height of at most 255,
gives the same answer under two tweaked-hash oracles and two grinding
oracles that agree on in-range addresses. -/
theorem shrincsVerifyStatefulWith_congr {T T' : TweakOracle} {G G' : GrindOracle}
    (hT : TweakAgree T T') (hG : GrindAgree G G')
    (message signature ctx pkSeed slRoot sfRoot : List UInt8) {leafHeight : Nat}
    (hh : leafHeight ≤ fxmssHeight) :
    shrincsVerifyStatefulWith T G message signature ctx pkSeed slRoot sfRoot leafHeight =
      shrincsVerifyStatefulWith T' G' message signature ctx pkSeed slRoot sfRoot leafHeight := by
  unfold shrincsVerifyStatefulWith
  dsimp only
  rw [fxmssPubkeyFromSigWith_congr hT hG _ _ _ hh
    (fromBytesBE_slice_leafIndexSize_lt signature _)]

/-- Verification gives the same answer under two tweaked-hash oracles and two
grinding oracles that agree on in-range addresses, on every input. -/
theorem shrincsVerifyWith_congr {T T' : TweakOracle} {G G' : GrindOracle}
    (hT : TweakAgree T T') (hG : GrindAgree G G')
    (message signature ctx shrincsPubkey : List UInt8) :
    shrincsVerifyWith T G message signature ctx shrincsPubkey =
      shrincsVerifyWith T' G' message signature ctx shrincsPubkey := by
  unfold shrincsVerifyWith
  split
  · rfl
  split
  · rfl
  dsimp only
  cases signature with
  | nil => rfl
  | cons indicator rest =>
    dsimp only
    have := indicator.toNat_lt
    rw [slhDsaVerifyWith_congr hT,
      shrincsVerifyStatefulWith_congr hT hG _ _ _ _ _ _ (by simp only [fxmssHeight]; omega)]

/-- The result of verification depends on the tweaked hash and `H_grind` only at
in-range addresses: with any oracles that agree with the scheme's tweaked hash
and `H_grind` at every in-range address in their place, it returns the same
answer, for every message, signature, context and public key. -/
theorem shrincsVerifyWith_eq_shrincsVerify {T : TweakOracle} {G : GrindOracle}
    (hT : TweakAgree T tweak) (hG : GrindAgree G hGrind)
    (message signature ctx shrincsPubkey : List UInt8) :
    shrincsVerifyWith T G message signature ctx shrincsPubkey =
      shrincsVerify message signature ctx shrincsPubkey := by
  rw [shrincsVerifyWith_congr hT hG, shrincsVerifyWith_tweak]

end BtcLean.Shrincs
