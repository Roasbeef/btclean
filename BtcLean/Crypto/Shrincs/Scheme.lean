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

  - `shrincsVerify` is total and returns `false` on every malformed input. It
    returns `false` for a context longer than 255 bytes, where the reference
    raises `OverflowError` from `len(ctx).to_bytes(1)` (on both paths, after
    the empty-signature check). This is the one input on which the two
    differ, and only in that the reference raises instead of returning.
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
    caller has checked that. Here an invalid structure selects no leaf.

  Checked claims:
  - `shrincsKeygen_length`: keys are 82 and 48 bytes.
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

end BtcLean.Shrincs
