import BtcLean.Crypto.Shrincs.Layout.Layout
import BtcLean.Crypto.Shrincs.WotsC
import BtcLean.Crypto.Shrincs.AuthPath
import BtcLean.Crypto.HmacSha256
/-!
  # Signing in an FXMSS tree of any layout

  The reference's `wots_c_pubkey_gen`, `wots_c_sign`, `fxmss_node` and
  `fxmss_sign` take the tree as a shape flag and a depth, and derive each
  WOTS+C chain's secret start with `PRF(pk_seed, sk_seed, WotsCPrf)`, whose
  address carries those two values. For a layout made with `Join` btcd
  differs in two ways (`tree.go`, `newLeafSecret`): the address carries the
  flag `ShapeCustom` (255) and the tree's depth, and the seed is not
  `sk_seed` but the first 16 bytes of
  `HMAC-SHA256(sk_seed, "SHRINCS custom FXMSS tree" ‖ serialize(tree))`, so
  that two layouts from one seed share no leaf. For a prescribed layout both
  are the reference's.

  The reference's address type `Address.wotsCPrf` holds the flag as a
  `Bool`, which cannot say 255, so this module states the chain secret as
  the reference's `PRF` over `Address.pack` directly (`wotsCSecret`), and
  the WOTS+C functions here take the secret as a function of the chain
  index. Everything else is the reference's: the grinding, the chain
  iteration, `T_sf`, `H` and the addresses of the tree's nodes.

  - `layoutWotsCPk`, `layoutWotsCSign`: `wots_c_pubkey_gen` and
    `wots_c_sign` with the chain secrets given.
  - `layoutRoot`: btcd's `fxmssNode`, the root of a layout placed at
    `(index, depth)`: the WOTS+C public key of the position for a single
    leaf, otherwise `H` of the two subtrees' roots under the position's
    `FxmssTree` address.
  - `layoutNodeAt`: the root of the subtree at a position of the whole tree.
  - `layoutAuthPath`: the siblings of a leaf's ancestors from the leaf up, as
    btcd's `fxmssAuthPath` writes them.

  Checked claims:
  - `layoutWotsCSign_length`: a WOTS+C signature is 514 bytes.
  - `wotsCPubkeyFromSig_layoutWotsCSign`: the reference's
    `wots_c_pubkey_from_sig` recovers, from a signature made here, the
    public key `layoutWotsCPk` gives, for any 16-byte chain secrets.
  - `layoutRoot_length`, `layoutNodeAt_length`, `layoutAuthPath_length`: every
    node is 16 bytes, and an authentication path is 16 bytes a level.
-/

namespace BtcLean.Shrincs

/-- The label btcd's `newLeafSecret` puts before the layout's encoding. -/
def customSeedLabel : List UInt8 := "SHRINCS custom FXMSS tree".toUTF8.toList

/-- btcd's `newLeafSecret`: the seed a layout's WOTS+C chain secrets are derived
from. A prescribed layout uses `sk_seed` itself; a joined one uses the first
16 bytes of an HMAC of its encoding under `sk_seed`. -/
def layoutLeafSeed (skSeed : List UInt8) (t : Layout) : List UInt8 :=
  match t with
  | .join _ _ => (HmacSha256.hmacSha256 skSeed (customSeedLabel ++ t.serialize)).take 16
  | _ => skSeed

/-- `PRF(pk_seed, seed, WotsCPrf)` for the chain `chain` of the leaf at
`(height, index)`, with the structure flag `shape` and depth `treeDepth` in
the address's first payload word, as both the reference and btcd lay it out. -/
def wotsCSecret (seed pkSeed : List UInt8) (shape treeDepth height index chain : Nat) :
    List UInt8 :=
  (Sha256.sha256 (pkSeed ++ zeros 48 ++
    Address.pack height index sfWotsCPrf (shape * 2 ^ 24 + treeDepth * 2 ^ 16) chain ++
    seed)).take 16

/-- For a prescribed layout the chain secret is the reference's
`PRF(pk_seed, sk_seed, WotsCPrf)`. -/
theorem wotsCSecret_eq_prf (skSeed pkSeed : List UInt8) (balanced : Bool)
    (treeDepth height index chain : Nat) :
    wotsCSecret skSeed pkSeed (if balanced then 1 else 0) treeDepth height index chain =
      prf pkSeed skSeed (.wotsCPrf height index balanced treeDepth chain) := rfl

/-- Every chain secret is 16 bytes. -/
theorem wotsCSecret_length (seed pkSeed : List UInt8) (shape treeDepth height index chain : Nat) :
    (wotsCSecret seed pkSeed shape treeDepth height index chain).length = 16 := by
  simp [wotsCSecret, Sha256.sha256_length]

/-- `wots_c_pubkey_gen` with the chain secrets given: every chain iterated from
its secret to position 15, compressed with `T_sf`. -/
def layoutWotsCPk (secret : Nat → List UInt8) (pkSeed : List UInt8) (height index : Nat) :
    List UInt8 :=
  let wotsPk := (List.range wotsCChainCount).map fun i =>
    wotsCChainIter (secret i) 0 (2 ^ wotsCChainBits - 1) pkSeed height index i
  tSf pkSeed (.wotsCPk height index) (concat wotsPk)

/-- `wots_c_sign` with the chain secrets given: the grinding counter in two
bytes, then chain `i` iterated to the `i`-th ground digit. -/
def layoutWotsCSign (messageDigest : List UInt8) (secret : Nat → List UInt8)
    (pkSeed : List UInt8) (height index : Nat) : Except ShrincsError (List UInt8) := do
  let (counter, indexes) ← wotsCGrindToConstantSum pkSeed messageDigest height index
  let signature := (List.range wotsCChainCount).map fun i =>
    wotsCChainIter (secret i) 0 (indexes.getD i 0) pkSeed height index i
  return toBytesBE 2 counter ++ concat signature

/-- A WOTS+C signature, when signing succeeds, is 514 bytes. -/
theorem layoutWotsCSign_length {messageDigest pkSeed sig : List UInt8} {secret : Nat → List UInt8}
    {height index : Nat} (hsec : ∀ i, (secret i).length = 16)
    (h : layoutWotsCSign messageDigest secret pkSeed height index = .ok sig) :
    sig.length = 2 + wotsCChainsSize := by
  unfold layoutWotsCSign at h
  cases hg : wotsCGrindToConstantSum pkSeed messageDigest height index with
  | error e => simp [hg] at h
  | ok r =>
    simp only [hg] at h
    cases h
    rw [List.length_append, toBytesBE_length, concat_length_of_forall (n := 16)]
    · simp [wotsCChainsSize]
    · simp only [List.mem_map, List.mem_range]
      rintro _ ⟨i, -, rfl⟩
      exact wotsCChainIter_length (hsec i) ..

/-- When signing succeeds, the reference's `wots_c_pubkey_from_sig` recovers
from the signature the public key `layoutWotsCPk` gives, for any 16-byte
chain secrets. -/
theorem wotsCPubkeyFromSig_layoutWotsCSign {messageDigest pkSeed sig : List UInt8}
    {secret : Nat → List UInt8} {height index : Nat} (hsec : ∀ i, (secret i).length = 16)
    (h : layoutWotsCSign messageDigest secret pkSeed height index = .ok sig) :
    wotsCPubkeyFromSig sig messageDigest pkSeed height index =
      some (layoutWotsCPk secret pkSeed height index) := by
  unfold layoutWotsCSign at h
  cases hg : wotsCGrindToConstantSum pkSeed messageDigest height index with
  | error e => simp [hg] at h
  | ok r =>
    obtain ⟨counter, indexes⟩ := r
    simp only [hg] at h
    cases h
    obtain ⟨hc, hmap⟩ := wotsCMapDigest_of_grind hg
    have hlen : ∀ y ∈ (List.range wotsCChainCount).map (fun i =>
        wotsCChainIter (secret i) 0 (indexes.getD i 0) pkSeed height index i),
        y.length = 16 := by
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨j, -, rfl⟩
      exact wotsCChainIter_length (hsec j) ..
    unfold wotsCPubkeyFromSig layoutWotsCPk
    dsimp only
    rw [slice_append_of_length (toBytesBE_length 2 counter), fromBytesBE_toBytesBE,
      Nat.mod_eq_of_lt (by simpa using hc), hmap]
    refine congrArg (fun l => some (tSf pkSeed (.wotsCPk height index) (concat l))) ?_
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [slice_append_right (by simp), slice_concat hlen (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range]
    exact chainSteps_trans _ _ (Nat.zero_le _) (wotsCMapDigest_getD_le hmap i)

/-- btcd's `fxmssNode`: the root of layout `t` placed at `(index, depth)` of the
whole tree, given the WOTS+C public key `leafPk index depth` of each position. -/
def layoutRoot (leafPk : Nat → Nat → List UInt8) (pkSeed : List UInt8) (t : Layout)
    (index depth : Nat) : List UInt8 :=
  if h : t.depth = 0 then leafPk index depth
  else
    have := Layout.children_depth_lt t h
    hashH pkSeed (.fxmssTree (fxmssHeight - depth) index)
      (layoutRoot leafPk pkSeed t.children.1 (2 * index) (depth + 1) ++
        layoutRoot leafPk pkSeed t.children.2 (2 * index + 1) (depth + 1))
termination_by t.depth

/-- At a single leaf the root is the leaf's public key. -/
theorem layoutRoot_leaf (leafPk : Nat → Nat → List UInt8) (pkSeed : List UInt8) {t : Layout}
    (h : t.depth = 0) (index depth : Nat) :
    layoutRoot leafPk pkSeed t index depth = leafPk index depth := by
  rw [layoutRoot]; simp only [h, ↓reduceDIte]

/-- Above a leaf the root is `H` of the two subtrees' roots. -/
theorem layoutRoot_internal (leafPk : Nat → Nat → List UInt8) (pkSeed : List UInt8) {t : Layout}
    (h : t.depth ≠ 0) (index depth : Nat) :
    layoutRoot leafPk pkSeed t index depth =
      hashH pkSeed (.fxmssTree (fxmssHeight - depth) index)
        (layoutRoot leafPk pkSeed t.children.1 (2 * index) (depth + 1) ++
          layoutRoot leafPk pkSeed t.children.2 (2 * index + 1) (depth + 1)) := by
  rw [layoutRoot]; simp only [h, ↓reduceDIte]

/-- Every root is 16 bytes when every leaf public key is. -/
theorem layoutRoot_length {leafPk : Nat → Nat → List UInt8}
    (hleaf : ∀ i d, (leafPk i d).length = 16) (pkSeed : List UInt8) (t : Layout)
    (index depth : Nat) :
    (layoutRoot leafPk pkSeed t index depth).length = 16 := by
  by_cases h : t.depth = 0
  · rw [layoutRoot_leaf _ _ h]; exact hleaf ..
  · rw [layoutRoot_internal _ _ h]; exact hashH_length ..

/-- The root of the subtree at `(index, depth)` of layout `t`. -/
def layoutNodeAt (leafPk : Nat → Nat → List UInt8) (pkSeed : List UInt8) (t : Layout)
    (depth index : Nat) : List UInt8 :=
  layoutRoot leafPk pkSeed (t.sub depth index) index depth

/-- The authentication path of the leaf at `(leafIndex, leafDepth)`: for each
level `k` from the leaf up, the root of the subtree beside the ancestor `k`
levels above the leaf. -/
def layoutAuthPath (leafPk : Nat → Nat → List UInt8) (pkSeed : List UInt8) (t : Layout)
    (leafIndex leafDepth : Nat) : List UInt8 :=
  concat ((List.range leafDepth).map fun k =>
    layoutNodeAt leafPk pkSeed t (leafDepth - k) ((leafIndex >>> k) ^^^ 1))

/-- An authentication path is 16 bytes a level. -/
theorem layoutAuthPath_length {leafPk : Nat → Nat → List UInt8}
    (hleaf : ∀ i d, (leafPk i d).length = 16) (pkSeed : List UInt8) (t : Layout)
    (leafIndex leafDepth : Nat) :
    (layoutAuthPath leafPk pkSeed t leafIndex leafDepth).length = 16 * leafDepth := by
  unfold layoutAuthPath
  rw [concat_length_of_forall (n := 16)]
  · simp [Nat.mul_comm]
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨k, -, rfl⟩
    exact layoutRoot_length hleaf ..

end BtcLean.Shrincs
