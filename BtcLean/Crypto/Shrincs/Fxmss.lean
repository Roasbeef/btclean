import BtcLean.Crypto.Shrincs.WotsC
import BtcLean.Crypto.Shrincs.AuthPath
/-!
  # The FXMSS tree of the stateful path

  The reference's FXMSS functions: the recursive node computation for a
  balanced (BXMSS) or unbalanced (UXMSS) tree, signing (a WOTS+C signature
  plus the authentication path), and root recovery from a signature. Node
  positions are `(index, height)` with `height = FXMSS_HEIGHT - depth`.

  `fxmssNode` recurses on the node height, so its termination is
  structural. At height `0` it returns the WOTS+C leaf without testing the
  leaf condition. The reference would recurse to height `-1` there and never
  return, but no call reaches height `0` at a non-leaf: the tree depth is at
  most `255 = FXMSS_HEIGHT`, the recursion stops at depth `tree_depth`, and a
  node at height `0` has depth 255.

  `fxmss_sign` asserts that the signing leaf is a leaf of the tree. That is
  the signer's precondition, which `shrincs_sf_leaf_select` establishes; it
  is not modelled. `fxmss_pubkey_from_sig` asserts that the authentication
  path has `16 * leaf_depth` bytes and that `leaf_index < 2 ** leaf_depth`
  when `leaf_depth < FXMSS_INDEX_BITS`. Its only caller, `shrincs_verify`,
  returns `false` before the call unless both hold (it checks the FXMSS
  part's length and the index bound), so those assertions are not modelled
  either.

  Checked claims:
  - `fxmssSign_length`: an FXMSS signature has 514 bytes plus 16 per level
    of the leaf's depth.
-/

namespace BtcLean.Shrincs

/-- `fxmss_node`: the node at `(nodeIndex, nodeHeight)` of the FXMSS tree of
the given shape and depth: the WOTS+C public key of the node when it is a
leaf (at depth `treeDepth`, or index 1 of an unbalanced tree), otherwise `H`
of its two children under the node's `FxmssTree` address. -/
def fxmssNode (skSeed : List UInt8) (nodeIndex nodeHeight : Nat) (pkSeed : List UInt8)
    (treeBalanced : Bool) (treeDepth : Nat) : List UInt8 :=
  match nodeHeight with
  | 0 => wotsCPubkeyGen skSeed pkSeed 0 nodeIndex treeBalanced treeDepth
  | childHeight + 1 =>
    if fxmssHeight - (childHeight + 1) = treeDepth ∨ (!treeBalanced ∧ nodeIndex = 1) then
      wotsCPubkeyGen skSeed pkSeed (childHeight + 1) nodeIndex treeBalanced treeDepth
    else
      let lchildIndex := nodeIndex <<< 1
      let lchild := fxmssNode skSeed lchildIndex childHeight pkSeed treeBalanced treeDepth
      let rchild := fxmssNode skSeed (lchildIndex + 1) childHeight pkSeed treeBalanced treeDepth
      hashH pkSeed (.fxmssTree (childHeight + 1) nodeIndex) (lchild ++ rchild)

/-- `fxmss_sign`: the WOTS+C signature of the leaf `(leafIndex, leafHeight)` on
a 32-byte digest, followed by the sibling of the leaf's ancestor at each level
below the root; or `WotsCGrindExhausted`. -/
def fxmssSign (messageDigest skSeed : List UInt8) (leafIndex leafHeight : Nat)
    (pkSeed : List UInt8) (treeBalanced : Bool) (treeDepth : Nat) :
    Except ShrincsError (List UInt8) := do
  let leafDepth := fxmssHeight - leafHeight
  let sig ← wotsCSign messageDigest skSeed pkSeed leafHeight leafIndex treeBalanced treeDepth
  return sig ++ concat ((List.range leafDepth).map fun level =>
    fxmssNode skSeed ((leafIndex >>> level) ^^^ 1) (leafHeight + level) pkSeed treeBalanced
      treeDepth)

/-- `fxmss_pubkey_from_sig`: the FXMSS root a signature implies, or `none` when
its WOTS+C counter is invalid: the WOTS+C public key recovered from the first
`2 + WOTS_C_CHAINS_SIZE` bytes, climbed through the authentication path in
the rest. -/
def fxmssPubkeyFromSig (leafIndex leafHeight : Nat) (signature messageDigest pkSeed : List UInt8) :
    Option (List UInt8) :=
  let wotsSig := slice signature 0 (2 + wotsCChainsSize)
  let xmssAuth := slice signature (2 + wotsCChainsSize) signature.length
  let leafDepth := fxmssHeight - leafHeight
  match wotsCPubkeyFromSig wotsSig messageDigest pkSeed leafHeight leafIndex with
  | none => none
  | some node =>
    some (merkleAuthRoot pkSeed (fun h i => .fxmssTree (leafHeight + h) i) leafIndex xmssAuth
      node leafDepth)

/-- Every FXMSS node is 16 bytes. -/
theorem fxmssNode_length (skSeed : List UInt8) (nodeIndex nodeHeight : Nat)
    (pkSeed : List UInt8) (treeBalanced : Bool) (treeDepth : Nat) :
    (fxmssNode skSeed nodeIndex nodeHeight pkSeed treeBalanced treeDepth).length = 16 := by
  cases nodeHeight with
  | zero => simp [fxmssNode, wotsCPubkeyGen]
  | succ h => unfold fxmssNode; split <;> simp [wotsCPubkeyGen]

/-- An FXMSS signature, when signing succeeds, is
`2 + WOTS_C_CHAINS_SIZE + 16 * (FXMSS_HEIGHT - leafHeight)` bytes. -/
theorem fxmssSign_length {messageDigest skSeed : List UInt8} {leafIndex leafHeight : Nat}
    {pkSeed : List UInt8} {treeBalanced : Bool} {treeDepth : Nat} {sig : List UInt8}
    (h : fxmssSign messageDigest skSeed leafIndex leafHeight pkSeed treeBalanced treeDepth =
      .ok sig) : sig.length = 2 + wotsCChainsSize + 16 * (fxmssHeight - leafHeight) := by
  unfold fxmssSign at h
  cases hw : wotsCSign messageDigest skSeed pkSeed leafHeight leafIndex treeBalanced treeDepth with
  | error e => simp [hw] at h
  | ok w =>
    simp only [hw] at h
    cases h
    rw [List.length_append, wotsCSign_length hw, concat_length_of_forall (n := 16)]
    · simp; ring
    · simp only [List.mem_map, List.mem_range]
      rintro _ ⟨i, -, rfl⟩
      exact fxmssNode_length ..

end BtcLean.Shrincs
