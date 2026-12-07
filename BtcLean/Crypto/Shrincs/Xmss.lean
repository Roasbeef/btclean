import BtcLean.Crypto.Shrincs.WotsTw
import BtcLean.Crypto.Shrincs.AuthPath
/-!
  # XMSS trees of the hypertree

  The reference's XMSS functions (SLH-DSA Algorithms 9 to 11): the
  recursive node computation, signing (a WOTS-TW signature plus the
  authentication path), and root recovery from a signature. `xmssNode`
  recurses on the node height, so its termination is structural.

  Checked claims:
  - `xmssSign_length`: an XMSS signature is 704 bytes.
  - `xmssPubkeyFromSig_xmssSign`: the root recovered from a signature is the
    tree's node above the signing leaf at height 9.
-/

namespace BtcLean.Shrincs

/-- `xmss_node`: the node at `(nodeIndex, nodeHeight)` of the XMSS tree
`(layer, treeAddress)`: the WOTS-TW public key of keypair `nodeIndex` at
height 0, otherwise `H` of its two children under the node's `XmssTree`
address. -/
def xmssNode (skSeed : List UInt8) (nodeIndex nodeHeight : Nat) (pkSeed : List UInt8)
    (layer treeAddress : Nat) : List UInt8 :=
  match nodeHeight with
  | 0 => wotsTwPubkeyGen skSeed pkSeed layer treeAddress nodeIndex
  | childHeight + 1 =>
    let lchildIndex := nodeIndex <<< 1
    let lchild := xmssNode skSeed lchildIndex childHeight pkSeed layer treeAddress
    let rchild := xmssNode skSeed (lchildIndex + 1) childHeight pkSeed layer treeAddress
    hashH pkSeed (.xmssTree layer treeAddress (childHeight + 1) nodeIndex) (lchild ++ rchild)

/-- `xmss_sign`: the WOTS-TW signature of keypair `keypairIndex` on a 16-byte
message, followed by the sibling of the leaf's ancestor at each height
`j < SPHX_XMSS_HEIGHT`. -/
def xmssSign (message skSeed : List UInt8) (keypairIndex : Nat) (pkSeed : List UInt8)
    (layer treeAddress : Nat) : List UInt8 :=
  wotsTwSign message skSeed pkSeed layer treeAddress keypairIndex
    ++ concat ((List.range sphxXmssHeight).map fun j =>
      xmssNode skSeed ((keypairIndex >>> j) ^^^ 1) j pkSeed layer treeAddress)

/-- `xmss_pubkey_from_sig`: the XMSS root a signature implies: the WOTS-TW
public key recovered from the first `WOTS_TW_CHAINS_SIZE` bytes, climbed
through the authentication path in the rest. -/
def xmssPubkeyFromSig (keypairIndex : Nat) (signature message pkSeed : List UInt8)
    (layer treeAddress : Nat) : List UInt8 :=
  let wotsSig := slice signature 0 wotsTwChainsSize
  let xmssAuth := slice signature wotsTwChainsSize sphxXmssSignatureSize
  let node := wotsTwPubkeyFromSig wotsSig message pkSeed layer treeAddress keypairIndex
  merkleAuthRoot pkSeed (fun h i => .xmssTree layer treeAddress h i) keypairIndex xmssAuth node
    sphxXmssHeight

/-- Every XMSS node is 16 bytes. -/
theorem xmssNode_length (skSeed : List UInt8) (nodeIndex nodeHeight : Nat) (pkSeed : List UInt8)
    (layer treeAddress : Nat) :
    (xmssNode skSeed nodeIndex nodeHeight pkSeed layer treeAddress).length = 16 := by
  cases nodeHeight <;> simp [xmssNode, wotsTwPubkeyGen]

/-- An XMSS signature is `SPHX_XMSS_SIGNATURE_SIZE` (704) bytes. -/
theorem xmssSign_length (message skSeed : List UInt8) (keypairIndex : Nat) (pkSeed : List UInt8)
    (layer treeAddress : Nat) :
    (xmssSign message skSeed keypairIndex pkSeed layer treeAddress).length =
      sphxXmssSignatureSize := by
  rw [xmssSign, List.length_append, wotsTwSign_length, concat_length_of_forall (n := 16)]
  · simp [sphxXmssSignatureSize]; ring
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨i, -, rfl⟩
    exact xmssNode_length ..

/-- The root recovered from the XMSS signature of keypair `keypairIndex` is the
node `SPHX_XMSS_HEIGHT` levels above that leaf. -/
theorem xmssPubkeyFromSig_xmssSign (message skSeed : List UInt8) (keypairIndex : Nat)
    (pkSeed : List UInt8) (layer treeAddress : Nat) :
    xmssPubkeyFromSig keypairIndex (xmssSign message skSeed keypairIndex pkSeed layer treeAddress)
        message pkSeed layer treeAddress =
      xmssNode skSeed (keypairIndex >>> sphxXmssHeight) sphxXmssHeight pkSeed layer
        treeAddress := by
  have hauth : (concat ((List.range sphxXmssHeight).map fun j =>
      xmssNode skSeed ((keypairIndex >>> j) ^^^ 1) j pkSeed layer treeAddress)).length =
        sphxXmssSignatureSize - wotsTwChainsSize := by
    rw [concat_length_of_forall (n := 16)]
    · simp [sphxXmssSignatureSize, Nat.mul_comm]
    · simp only [List.mem_map]
      rintro _ ⟨j, -, rfl⟩
      exact xmssNode_length ..
  unfold xmssPubkeyFromSig xmssSign
  dsimp only
  rw [slice_append_of_length (wotsTwSign_length ..),
    slice_append_rest (wotsTwSign_length ..) (by rw [hauth]; simp [sphxXmssSignatureSize]),
    wotsTwPubkeyFromSig_wotsTwSign]
  exact merkleAuthRoot_concat pkSeed _ (fun k j => xmssNode skSeed j k pkSeed layer treeAddress)
    keypairIndex sphxXmssHeight (fun _ _ => xmssNode_length ..)
    (fun k _ => by simp [xmssNode, Nat.shiftLeft_eq, Nat.mul_comm])

end BtcLean.Shrincs
