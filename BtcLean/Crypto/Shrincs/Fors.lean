import BtcLean.Crypto.Shrincs.Hash
import BtcLean.Crypto.Shrincs.Base2b
import BtcLean.Crypto.Shrincs.AuthPath
/-!
  # FORS, the few-time signature of the stateless path

  The reference's FORS functions (SLH-DSA Algorithms 14 to 17): secret
  preimage generation, the recursive node computation, signing, and public
  key recovery. Leaf and node indexes run across the whole forest: node `l`
  of tree `t` at height `h` has index `t * 2 ** (SPHX_FORS_HEIGHT - h) + l`.
  `forsNode` recurses on the node height, so its termination is structural.

  The reference appends each preimage and sibling to the signature in turn;
  here the signature is the concatenation of the same blocks in the same
  order.

  Checked claims:
  - `forsSign_length`: a FORS signature is 2,240 bytes.
-/

namespace BtcLean.Shrincs

/-- `fors_sk_gen`: the secret preimage of the forest-wide leaf `nodeIndex` of
the FORS keypair `keypairIndex` in the XMSS tree `(layer, treeAddress)`. -/
def forsSkGen (skSeed pkSeed : List UInt8) (layer treeAddress keypairIndex nodeIndex : Nat) :
    List UInt8 :=
  prf pkSeed skSeed (.forsPrf layer treeAddress keypairIndex nodeIndex)

/-- `fors_node`: the forest-wide node `(nodeIndex, nodeHeight)`: `F` of the
leaf's preimage at height 0, otherwise `H` of its two children, each under
the node's `ForsTree` address. -/
def forsNode (skSeed : List UInt8) (nodeIndex nodeHeight : Nat) (pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) : List UInt8 :=
  match nodeHeight with
  | 0 =>
    let preimage := forsSkGen skSeed pkSeed layer treeAddress keypairIndex nodeIndex
    hashF pkSeed (.forsTree layer treeAddress keypairIndex 0 nodeIndex) preimage
  | childHeight + 1 =>
    let lchildIndex := nodeIndex <<< 1
    let lchild := forsNode skSeed lchildIndex childHeight pkSeed layer treeAddress keypairIndex
    let rchild :=
      forsNode skSeed (lchildIndex + 1) childHeight pkSeed layer treeAddress keypairIndex
    hashH pkSeed (.forsTree layer treeAddress keypairIndex (childHeight + 1) nodeIndex)
      (lchild ++ rchild)

/-- `fors_sign`: for each of the `SPHX_FORS_COUNT` trees, the preimage of the
leaf the digest's 13-bit digit selects, followed by that leaf's
authentication path. -/
def forsSign (messageDigest skSeed pkSeed : List UInt8) (layer treeAddress keypairIndex : Nat) :
    List UInt8 :=
  let indexSet := base2b messageDigest sphxForsHeight sphxForsCount
  concat <| (List.range sphxForsCount).map fun i =>
    let treeIndex := i * 2 ^ sphxForsHeight + indexSet.getD i 0
    forsSkGen skSeed pkSeed layer treeAddress keypairIndex treeIndex
      ++ concat ((List.range sphxForsHeight).map fun j =>
        forsNode skSeed ((treeIndex >>> j) ^^^ 1) j pkSeed layer treeAddress keypairIndex)

/-- `fors_pubkey_from_sig`: the FORS public key a signature implies: each
tree's root, climbed from `F` of its preimage through its authentication
path, the roots compressed with `T_k`. -/
def forsPubkeyFromSig (signature messageDigest pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) : List UInt8 :=
  let indexSet := base2b messageDigest sphxForsHeight sphxForsCount
  let roots := (List.range sphxForsCount).map fun i =>
    let signatureOffset := i * 16 * (sphxForsHeight + 1)
    let preimage := slice signature signatureOffset (signatureOffset + 16)
    let treeIndex := i * 2 ^ sphxForsHeight + indexSet.getD i 0
    let node := hashF pkSeed (.forsTree layer treeAddress keypairIndex 0 treeIndex) preimage
    let auth := slice signature (signatureOffset + 16)
      (signatureOffset + 16 * (sphxForsHeight + 1))
    merkleAuthRoot pkSeed (fun h j => .forsTree layer treeAddress keypairIndex h j) treeIndex
      auth node sphxForsHeight
  tK pkSeed (.forsRoots layer treeAddress keypairIndex) (concat roots)

/-- Every FORS node is 16 bytes. -/
theorem forsNode_length (skSeed : List UInt8) (nodeIndex nodeHeight : Nat) (pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) :
    (forsNode skSeed nodeIndex nodeHeight pkSeed layer treeAddress keypairIndex).length = 16 := by
  cases nodeHeight <;> simp [forsNode]

/-- A FORS signature is `FORS_SIGNATURE_SIZE` (2,240) bytes. -/
theorem forsSign_length (messageDigest skSeed pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) :
    (forsSign messageDigest skSeed pkSeed layer treeAddress keypairIndex).length =
      forsSignatureSize := by
  rw [forsSign, concat_length_of_forall (n := 16 * (sphxForsHeight + 1))]
  · simp [forsSignatureSize]; ring
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨i, -, rfl⟩
    rw [List.length_append, forsSkGen, prf_length, concat_length_of_forall (n := 16)]
    · simp; ring
    · simp only [List.mem_map, List.mem_range]
      rintro _ ⟨j, -, rfl⟩
      exact forsNode_length ..

end BtcLean.Shrincs
