import BtcLean.Crypto.Shrincs.SlhDsa
import BtcLean.Crypto.Shrincs.Fxmss
/-!
  # SHRINCS key generation, signing and verification

  The reference's top-level functions: `shrincs_keygen`,
  `shrincs_pubkey_from_seckey`, `shrincs_sf_leaf_select`, `shrincs_sign` and
  `shrincs_verify`.

  A secret key is 82 bytes, `sk_seed ‖ sk_prf ‖ pk_seed ‖ sl_root ‖
  sf_structure ‖ sf_root`, and a public key is 48 bytes,
  `pk_seed ‖ sl_root ‖ sf_root`. A signature starts with an indicator byte:
  `FXMSS_HEIGHT = 255` for a stateless signature, otherwise the height of the
  stateful signing leaf.

  How the reference's preconditions are modelled:

  - `shrincsVerify` is total and returns `false` on every malformed input.
    For a context longer than 255 bytes the reference either raises
    `OverflowError` from `len(ctx).to_bytes(1)` or returns `False`: on the
    stateless path it always raises, and on the stateful path it raises only
    once the size, index-range and FXMSS-length checks have passed,
    returning `False` when one of them fails first. Lean returns `false`.
    This is the one input on which the two differ, and only in that the
    reference may raise instead of returning.
  - The reference's final `else` branch (an indicator below 0) cannot be
    reached with a byte, so it has no counterpart.
  - `fxmss_pubkey_from_sig`'s two assertions hold whenever `shrincsVerify`
    calls it: the call follows the checks that the FXMSS part has
    `2 + WOTS_C_CHAINS_SIZE + 16 * leaf_depth` bytes and that
    `leaf_index < 2 ** leaf_depth` when `leaf_depth < FXMSS_INDEX_BITS`.
  - `shrincs_keygen` and `shrincs_sign` unpack the two structure bytes with
    `tree_shape, tree_depth = sf_structure`, which raises unless there are
    exactly two. Here a structure of another length (from a structure
    argument, or a secret key shorter than 66 bytes) returns
    `InvalidFxmssStructure`.
  - `shrincs_sf_leaf_select` asserts that the structure is valid; its only
    caller has checked that. Here an unknown shape, or a structure that is
    not two bytes, selects no leaf. A balanced depth above
    `BXMSS_MAX_DEPTH` is not rejected here (`shrincsSfLeafSelect [1, 200]
    (some 5)` selects a leaf); `shrincsSign` rejects it before the call.

  Checked claims:
  - `shrincsKeygen_length`: keys are 82 and 48 bytes.
  - `shrincsVerify_shrincsSign`: for a key pair from `shrincsKeygen`, every
    signature `shrincsSign` returns verifies, on the stateless and the
    stateful path.
-/

namespace BtcLean.Shrincs

/-- `shrincs_keygen`: for a valid two-byte FXMSS structure, the 82-byte secret
key and 48-byte public key of a 48-byte seed, with `sl_root` the root of the
top hypertree XMSS tree and `sf_root` the root of the FXMSS tree; otherwise
`InvalidFxmssStructure`. -/
def shrincsKeygen (seed sfStructure : List UInt8) :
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
        let slRoot := xmssNode skSeed 0 sphxXmssHeight pkSeed (sphxLayerCount - 1) 0
        let sfRoot := fxmssNode skSeed 0 fxmssHeight pkSeed treeBalanced treeDepth.toNat
        .ok (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ sfStructure ++ sfRoot,
          pkSeed ++ slRoot ++ sfRoot)
  | _ => .error .invalidFxmssStructure

/-- `shrincs_pubkey_from_seckey`: the stored `pk_seed`, `sl_root` and `sf_root`
of a secret key, in that order. -/
def shrincsPubkeyFromSeckey (shrincsSeckey : List UInt8) : List UInt8 :=
  slice shrincsSeckey 32 64 ++ slice shrincsSeckey 66 82

/-- `shrincs_sf_leaf_select`: the `(index, height)` of the stateful leaf that
the counter `stateCtr` selects, or `none` when there is no counter, the tree
has depth 0, or the counter is past the tree's last leaf. An unbalanced tree
of depth `d` uses index 1 at depths `1, ..., d` and then index 0 at depth `d`;
a balanced tree uses the leaves at depth `d` from left to right. -/
def shrincsSfLeafSelect (sfStructure : List UInt8) (stateCtr : Option Nat) :
    Option (Nat × Nat) :=
  match sfStructure, stateCtr with
  | [treeShape, treeDepth], some stateCtr =>
    let treeDepth := treeDepth.toNat
    if treeDepth = 0 then none
    else if treeShape.toNat = fxmssShapeUnbalanced then
      if stateCtr = treeDepth then some (0, fxmssHeight - treeDepth)
      else if stateCtr < treeDepth then some (1, fxmssHeight - 1 - stateCtr)
      else none
    else if treeShape.toNat = fxmssShapeBalanced then
      if treeDepth ≥ fxmssIndexBits ∨ stateCtr < 2 ^ treeDepth then
        some (stateCtr, fxmssHeight - treeDepth)
      else none
    else none
  | _, _ => none

/-- The byte width of a stateful signature's leaf index at depth `leafDepth`:
`ceildiv(min(leaf_depth, FXMSS_INDEX_BITS), 8)`. -/
def leafIndexSize (leafDepth : Nat) : Nat := ceilDiv (min leafDepth fxmssIndexBits) 8

/-- `shrincs_sign`: a stateful signature `leaf_height ‖ R ‖ leaf_index ‖ FXMSS
signature` when the counter selects a leaf, otherwise a stateless signature
`0xFF ‖ SLH-DSA signature` of `sf_root ‖ message`; or an error for an invalid
structure or an exhausted grind. -/
def shrincsSign (message ctx shrincsSeckey : List UInt8) (stateCtr : Option Nat)
    (optRand : Option (List UInt8)) : Except ShrincsError (List UInt8) :=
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
            ++ slhDsaSign (sfRoot ++ message) ctx skSeed skPrf pkSeed slRoot optRand)
        | some (leafIndex, leafHeight) => do
          let boundMessage := contextPrefix ctx ++ slRoot ++ message
          let r := prfMsgSf skPrf pkSeed leafHeight leafIndex boundMessage
          let messageDigest := hMsgSf r pkSeed sfRoot leafHeight leafIndex boundMessage
          let fxmssSignature ← fxmssSign messageDigest skSeed leafIndex leafHeight pkSeed
            treeBalanced treeDepth.toNat
          let leafDepth := fxmssHeight - leafHeight
          let leafIndexBytes := toBytesBE (leafIndexSize leafDepth) leafIndex
          return toBytesBE 1 leafHeight ++ r ++ leafIndexBytes ++ fxmssSignature
  | _ => .error .invalidFxmssStructure

/-- The stateful branch of `shrincs_verify`, for a signature whose indicator
byte is `leafHeight < FXMSS_HEIGHT`: check the length, read `R` and the leaf
index, check the index fits the leaf depth and the FXMSS part has the length
the depth requires, then compare the recovered FXMSS root with `sfRoot`. -/
def shrincsVerifyStateful (message signature ctx pkSeed slRoot sfRoot : List UInt8)
    (leafHeight : Nat) : Bool :=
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
        match fxmssPubkeyFromSig leafIndex leafHeight fxmssSignature messageDigest pkSeed with
        | none => false
        | some root => root == sfRoot

/-- `shrincs_verify`: whether `signature` is a valid stateless or stateful
SHRINCS signature on `message` and `ctx` under the 48-byte public key;
`false` for a public key of another length, a context longer than 255 bytes,
or an empty signature. -/
def shrincsVerify (message signature ctx shrincsPubkey : List UInt8) : Bool :=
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
        slhDsaVerify (sfRoot ++ message) rest ctx pkSeed slRoot
      else
        shrincsVerifyStateful message signature ctx pkSeed slRoot sfRoot indicator.toNat

/-- From a 48-byte seed, a successful key generation gives an 82-byte secret
key and a 48-byte public key. -/
theorem shrincsKeygen_length {seed sfStructure seckey pubkey : List UInt8}
    (hseed : seed.length = 48) (h : shrincsKeygen seed sfStructure = .ok (seckey, pubkey)) :
    seckey.length = 82 ∧ pubkey.length = 48 := by
  unfold shrincsKeygen at h
  match sfStructure, h with
  | [treeShape, treeDepth], h =>
    simp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        simp only [List.length_append, slice_length (show 16 ≤ seed.length by omega),
          slice_length (show 32 ≤ seed.length by omega),
          slice_length (show 48 ≤ seed.length by omega), xmssNode_length, fxmssNode_length]
        simp

/-- A stateful signature `leafHeight ‖ r ‖ leafIndex ‖ fx` verifies when `r` is
16 bytes, the leaf index fits its byte width and (below 64 bits of depth)
the leaf depth, the FXMSS part has the length the depth requires, and the
root it recovers is `sfRoot`. -/
theorem shrincsVerifyStateful_append {message ctx pkSeed slRoot sfRoot r fx : List UInt8}
    {leafHeight leafIndex : Nat} (hh : leafHeight < fxmssHeight) (hr : r.length = 16)
    (hidx : leafIndex < 2 ^ (8 * leafIndexSize (fxmssHeight - leafHeight)))
    (hbound : fxmssHeight - leafHeight < fxmssIndexBits →
      leafIndex < 2 ^ (fxmssHeight - leafHeight))
    (hfx : fx.length = 2 + wotsCChainsSize + (fxmssHeight - leafHeight) * 16)
    (hroot : fxmssPubkeyFromSig leafIndex leafHeight fx (hMsgSf r pkSeed sfRoot leafHeight
      leafIndex (contextPrefix ctx ++ slRoot ++ message)) pkSeed = some sfRoot) :
    shrincsVerifyStateful message (toBytesBE 1 leafHeight ++ r ++
        toBytesBE (leafIndexSize (fxmssHeight - leafHeight)) leafIndex ++ fx) ctx pkSeed slRoot
      sfRoot leafHeight = true := by
  have hsize1 : 1 ≤ leafIndexSize (fxmssHeight - leafHeight) := by
    simp only [leafIndexSize, ceilDiv, fxmssIndexBits, fxmssHeight] at *; omega
  have hsize8 : leafIndexSize (fxmssHeight - leafHeight) ≤ 8 := by
    simp only [leafIndexSize, ceilDiv, fxmssIndexBits]; omega
  set size := leafIndexSize (fxmssHeight - leafHeight) with hsize
  have hr' : slice (toBytesBE 1 leafHeight ++ r ++ toBytesBE size leafIndex ++ fx) 1 17 = r := by
    rw [List.append_assoc, List.append_assoc, show (17 : Nat) = 1 + 16 from rfl,
      slice_append_at_length (toBytesBE_length ..), slice_append_of_length hr]
  have hprefix : (toBytesBE 1 leafHeight ++ r).length = 17 := by simp [hr]
  have hi : slice (toBytesBE 1 leafHeight ++ r ++ toBytesBE size leafIndex ++ fx) 17
      (17 + size) = toBytesBE size leafIndex := by
    rw [List.append_assoc _ _ fx, slice_append_at_length hprefix,
      slice_append_of_length (toBytesBE_length ..)]
  have hd : (toBytesBE 1 leafHeight ++ r ++ toBytesBE size leafIndex ++ fx).drop (17 + size) =
      fx := by
    exact List.drop_left' (by simp [hr]; omega)
  have hidx' : fromBytesBE (toBytesBE size leafIndex) = leafIndex := by
    rw [fromBytesBE_toBytesBE, Nat.mod_eq_of_lt]
    rwa [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  have hlen : (toBytesBE 1 leafHeight ++ r ++ toBytesBE size leafIndex ++ fx).length =
      17 + size + (2 + wotsCChainsSize + (fxmssHeight - leafHeight) * 16) := by
    simp only [List.length_append, toBytesBE_length, hr, hfx]
  unfold shrincsVerifyStateful
  rw [hlen, ite_eq_right (by simp only [shrincsSfSignatureSizeMin, shrincsSfSignatureSizeMax,
    fxmssSignatureSizeMin, fxmssSignatureSizeMax, wotsCChainsSize, wotsCChainCount, ceilDiv,
    wotsCChainBits, fxmssHeight] at *; omega)]
  dsimp only
  rw [← hsize, hr', hi, hidx', ite_eq_right (fun h => absurd (hbound h.1) (by omega)), hd,
    ite_eq_right (fun h => absurd hfx h), hroot]
  simp

/-- For a valid structure and a counter below `2 ^ 64`, a selected leaf lies
below height 255 and at depth at most the tree depth; in a balanced tree it
is at the tree depth, and in an unbalanced tree it has index 0 at the tree
depth or index 1; and its index is below `2 ^ depth` and below `2 ^ 64`. -/
theorem shrincsSfLeafSelect_eq_some {treeShape treeDepth : UInt8}
    {stateCtr leafIndex leafHeight : Nat}
    (hshape : treeShape.toNat = fxmssShapeUnbalanced ∨ treeShape.toNat = fxmssShapeBalanced)
    (hbal : treeShape.toNat = fxmssShapeBalanced → treeDepth.toNat ≤ bxmssMaxDepth)
    (hctr : stateCtr < 2 ^ 64)
    (h : shrincsSfLeafSelect [treeShape, treeDepth] (some stateCtr) =
      some (leafIndex, leafHeight)) :
    leafHeight < fxmssHeight ∧ fxmssHeight - leafHeight ≤ treeDepth.toNat ∧
      (treeShape.toNat = fxmssShapeBalanced ∨ leafIndex ≤ 1) ∧
      (fxmssHeight - leafHeight = treeDepth.toNat ∨
        (treeShape.toNat ≠ fxmssShapeBalanced ∧ leafIndex = 1)) ∧
      leafIndex < 2 ^ (fxmssHeight - leafHeight) ∧ leafIndex < 2 ^ 64 := by
  have hd := treeDepth.toNat_lt
  simp only [fxmssShapeUnbalanced, fxmssShapeBalanced, bxmssMaxDepth] at hshape hbal
  unfold shrincsSfLeafSelect at h
  simp only [fxmssShapeUnbalanced, fxmssShapeBalanced, fxmssIndexBits, fxmssHeight] at h ⊢
  split at h
  · cases h
  rcases hshape with hs | hs
  · simp only [hs, ↓reduceIte] at h
    split at h
    · cases h
      refine ⟨by omega, by omega, by omega, by omega, ?_, by omega⟩
      exact Nat.two_pow_pos _
    · split at h
      · cases h
        refine ⟨by omega, by omega, by omega, by omega, ?_, by omega⟩
        exact Nat.one_lt_two_pow (by omega)
      · cases h
  · simp only [hs, show (1 : Nat) ≠ 0 by omega, ↓reduceIte] at h
    by_cases hc : treeDepth.toNat ≥ 64 ∨ stateCtr < 2 ^ treeDepth.toNat
    · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hd64 := hbal hs
      refine ⟨by omega, by omega, by omega, by omega, ?_, hctr⟩
      rw [show 255 - (255 - treeDepth.toNat) = treeDepth.toNat by omega]
      rcases hc with hc | hc
      · rwa [show treeDepth.toNat = 64 by omega]
      · exact hc
    · simp only [hc, ↓reduceIte, reduceCtorEq] at h

/-- A signature by a secret key with 16-byte seeds and PRF key, a valid
structure, and the `slRoot` and `sfRoot` the seeds generate, on a context of
at most 255 bytes with a counter below `2 ^ 64`, verifies under the matching
public key. -/
theorem shrincsVerify_shrincsSign_of_parts
    {message ctx skSeed skPrf pkSeed slRoot sfRoot sig : List UInt8}
    {treeShape treeDepth : UInt8} {stateCtr : Option Nat} {optRand : Option (List UInt8)}
    (hskSeed : skSeed.length = 16) (hskPrf : skPrf.length = 16) (hpkSeed : pkSeed.length = 16)
    (hshape : treeShape.toNat = fxmssShapeUnbalanced ∨ treeShape.toNat = fxmssShapeBalanced)
    (hbal : treeShape.toNat = fxmssShapeBalanced → treeDepth.toNat ≤ bxmssMaxDepth)
    (hsl : slRoot = xmssNode skSeed 0 sphxXmssHeight pkSeed (sphxLayerCount - 1) 0)
    (hsf : sfRoot = fxmssNode skSeed 0 fxmssHeight pkSeed
      (decide (treeShape.toNat = fxmssShapeBalanced)) treeDepth.toNat)
    (hctx : ctx.length ≤ 255) (hctr : ∀ c, stateCtr = some c → c < 2 ^ 64)
    (hsign : shrincsSign message ctx
      (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ [treeShape, treeDepth] ++ sfRoot) stateCtr optRand =
        .ok sig) :
    shrincsVerify message sig ctx (pkSeed ++ slRoot ++ sfRoot) = true := by
  have hslLen : slRoot.length = 16 := hsl ▸ xmssNode_length ..
  have hsfLen : sfRoot.length = 16 := hsf ▸ fxmssNode_length ..
  have h0 : slice (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ [treeShape, treeDepth] ++ sfRoot) 0 16 =
      skSeed := slice_eq_of_eq_append (a := [])
        (b := skPrf ++ pkSeed ++ slRoot ++ [treeShape, treeDepth] ++ sfRoot)
        (by simp only [List.append_assoc, List.nil_append]) rfl (by simp [hskSeed])
  have h1 : slice (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ [treeShape, treeDepth] ++ sfRoot) 16 32 =
      skPrf := slice_eq_of_eq_append (a := skSeed)
        (b := pkSeed ++ slRoot ++ [treeShape, treeDepth] ++ sfRoot)
        (by simp only [List.append_assoc]) hskSeed (by simp [hskPrf])
  have h2 : slice (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ [treeShape, treeDepth] ++ sfRoot) 32 48 =
      pkSeed := slice_eq_of_eq_append (a := skSeed ++ skPrf)
        (b := slRoot ++ [treeShape, treeDepth] ++ sfRoot) (by simp only [List.append_assoc])
        (by simp [hskSeed, hskPrf]) (by simp [hpkSeed])
  have h3 : slice (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ [treeShape, treeDepth] ++ sfRoot) 48 64 =
      slRoot := slice_eq_of_eq_append (a := skSeed ++ skPrf ++ pkSeed)
        (b := [treeShape, treeDepth] ++ sfRoot) (by simp only [List.append_assoc])
        (by simp [hskSeed, hskPrf, hpkSeed]) (by simp [hslLen])
  have h4 : slice (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ [treeShape, treeDepth] ++ sfRoot) 64 66 =
      [treeShape, treeDepth] := slice_eq_of_eq_append (a := skSeed ++ skPrf ++ pkSeed ++ slRoot)
        (b := sfRoot) rfl (by simp [hskSeed, hskPrf, hpkSeed, hslLen]) rfl
  have h5 : slice (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ [treeShape, treeDepth] ++ sfRoot) 66 82 =
      sfRoot := slice_eq_of_eq_append (b := [])
        (a := skSeed ++ skPrf ++ pkSeed ++ slRoot ++ [treeShape, treeDepth]) (by simp)
        (by simp [hskSeed, hskPrf, hpkSeed, hslLen]) (by simp [hsfLen])
  unfold shrincsSign at hsign
  dsimp only at hsign
  rw [h0, h1, h2, h3, h4, h5] at hsign
  dsimp only at hsign
  have hc1 : ¬(treeShape.toNat ≠ fxmssShapeUnbalanced ∧ treeShape.toNat ≠ fxmssShapeBalanced) := by
    omega
  have hc2 : ¬(treeShape.toNat = fxmssShapeBalanced ∧ treeDepth.toNat > bxmssMaxDepth) :=
    fun h => absurd (hbal h.1) (by omega)
  rw [ite_eq_right hc1, ite_eq_right hc2] at hsign
  -- The public key's three fields.
  have hpk : (pkSeed ++ slRoot ++ sfRoot).length = 48 := by simp [hpkSeed, hslLen, hsfLen]
  have p0 : slice (pkSeed ++ slRoot ++ sfRoot) 0 16 = pkSeed :=
    slice_eq_of_eq_append (a := []) (b := slRoot ++ sfRoot)
      (by simp only [List.append_assoc, List.nil_append]) rfl (by simp [hpkSeed])
  have p1 : slice (pkSeed ++ slRoot ++ sfRoot) 16 32 = slRoot :=
    slice_eq_of_eq_append (a := pkSeed) (b := sfRoot) rfl hpkSeed (by simp [hslLen])
  have p2 : slice (pkSeed ++ slRoot ++ sfRoot) 32 48 = sfRoot :=
    slice_eq_of_eq_append (a := pkSeed ++ slRoot) (b := []) (by simp)
      (by simp [hpkSeed, hslLen]) (by simp [hsfLen])
  cases hsel : shrincsSfLeafSelect [treeShape, treeDepth] stateCtr with
  | none =>
    rw [hsel] at hsign
    cases hsign
    unfold shrincsVerify
    rw [ite_eq_right (fun h => absurd hpk h), ite_eq_right (by omega)]
    dsimp only
    rw [p0, p1, p2, show toBytesBE 1 fxmssHeight = [255] from rfl, List.singleton_append]
    dsimp only
    simp only [show UInt8.toNat 255 = fxmssHeight from rfl, ↓reduceIte]
    exact slhDsaVerify_slhDsaSign _ _ _ _ _ _ _ hsl
  | some p =>
    obtain ⟨leafIndex, leafHeight⟩ := p
    rw [hsel] at hsign
    obtain ⟨c, rfl⟩ : ∃ c, stateCtr = some c := by
      cases stateCtr with
      | none => simp [shrincsSfLeafSelect] at hsel
      | some c => exact ⟨c, rfl⟩
    obtain ⟨hh, hdepth, hshape', hleaf, hidxL, hidx64⟩ :=
      shrincsSfLeafSelect_eq_some hshape hbal (hctr c rfl) hsel
    dsimp only at hsign
    generalize hr : prfMsgSf skPrf pkSeed leafHeight leafIndex
      (contextPrefix ctx ++ slRoot ++ message) = r at hsign
    have hrLen : r.length = 16 := hr ▸ prfMsgSf_length ..
    cases hf : fxmssSign (hMsgSf r pkSeed sfRoot leafHeight leafIndex
        (contextPrefix ctx ++ slRoot ++ message)) skSeed leafIndex leafHeight pkSeed
        (decide (treeShape.toNat = fxmssShapeBalanced)) treeDepth.toNat with
    | error e => rw [hf] at hsign; cases hsign
    | ok fx =>
      simp only [hf] at hsign
      cases hsign
      have hfxLen := fxmssSign_length hf
      have hroot := fxmssPubkeyFromSig_fxmssSign hf (by omega) hdepth
        (by simpa using hshape') (by simpa using hleaf)
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hidxL, ← hsf] at hroot
      have hcons : toBytesBE 1 leafHeight ++ r ++
          toBytesBE (leafIndexSize (fxmssHeight - leafHeight)) leafIndex ++ fx =
          UInt8.ofNat leafHeight :: (r ++ toBytesBE (leafIndexSize (fxmssHeight - leafHeight))
            leafIndex ++ fx) := by
        simp [toBytesBE]
      have hto : (UInt8.ofNat leafHeight).toNat = leafHeight := by
        simp only [fxmssHeight] at hh
        simp [UInt8.toNat_ofNat']
        omega
      have hstate := shrincsVerifyStateful_append (message := message) (ctx := ctx)
        (slRoot := slRoot) hh hrLen ?_ (fun _ => hidxL) (by rw [hfxLen]; ring) hroot
      · unfold shrincsVerify
        rw [ite_eq_right (fun h => absurd hpk h), ite_eq_right (by omega)]
        dsimp only
        rw [p0, p1, p2, hcons]
        dsimp only
        rw [hto, ite_eq_right (by simp only [fxmssHeight] at hh ⊢; omega), ← hcons]
        exact hstate
      · have hmin : leafIndex < 2 ^ min (fxmssHeight - leafHeight) fxmssIndexBits := by
          rcases Nat.le_total (fxmssHeight - leafHeight) fxmssIndexBits with h | h
          · rwa [Nat.min_eq_left h]
          · rwa [Nat.min_eq_right h]
        refine lt_of_lt_of_le hmin (Nat.pow_le_pow_right (by omega) ?_)
        simp only [leafIndexSize, ceilDiv]
        omega

/-- For a key pair generated from a 48-byte seed, every signature that
`shrincsSign` returns on a context of at most 255 bytes, with a counter (if
any) below `2 ^ 64`, verifies: stateless and stateful signatures alike. -/
theorem shrincsVerify_shrincsSign {seed sfStructure seckey pubkey message ctx sig : List UInt8}
    {stateCtr : Option Nat} {optRand : Option (List UInt8)} (hseed : seed.length = 48)
    (hkey : shrincsKeygen seed sfStructure = .ok (seckey, pubkey)) (hctx : ctx.length ≤ 255)
    (hctr : ∀ c, stateCtr = some c → c < 2 ^ 64)
    (hsign : shrincsSign message ctx seckey stateCtr optRand = .ok sig) :
    shrincsVerify message sig ctx pubkey = true := by
  unfold shrincsKeygen at hkey
  match sfStructure, hkey with
  | [treeShape, treeDepth], hkey =>
    dsimp only at hkey
    split at hkey
    · cases hkey
    rename_i hc1
    split at hkey
    · cases hkey
    rename_i hc2
    cases hkey
    exact shrincsVerify_shrincsSign_of_parts (slice_length (by omega))
      (by rw [slice_length (by omega)]) (by rw [slice_length (by omega)]) (by omega)
      (fun h => by omega) rfl rfl hctx hctr hsign
  | [], hkey => cases hkey
  | [_], hkey => cases hkey
  | _ :: _ :: _ :: _, hkey => cases hkey

end BtcLean.Shrincs
