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
  - `forsPubkeyFromSig_forsSign`: the public key recovered from a signature is
    `T_k` of the forest's roots, for every digest.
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

/-- The FORS public key recovered from a signature on a digest is `T_k` of the
roots of the `SPHX_FORS_COUNT` trees, whatever the digest. -/
theorem forsPubkeyFromSig_forsSign (messageDigest skSeed pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) :
    forsPubkeyFromSig (forsSign messageDigest skSeed pkSeed layer treeAddress keypairIndex)
        messageDigest pkSeed layer treeAddress keypairIndex =
      tK pkSeed (.forsRoots layer treeAddress keypairIndex) (concat ((List.range sphxForsCount).map
        fun i => forsNode skSeed i sphxForsHeight pkSeed layer treeAddress keypairIndex)) := by
  unfold forsPubkeyFromSig forsSign
  dsimp only
  refine congrArg (fun l => tK pkSeed (.forsRoots layer treeAddress keypairIndex) (concat l)) ?_
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  -- The `i`-th block of the signature: the preimage and its authentication path.
  set digit := (base2b messageDigest sphxForsHeight sphxForsCount).getD i 0 with hdigit
  have hdigit_lt : digit < 2 ^ sphxForsHeight := base2b_getD_lt ..
  set treeIndex := i * 2 ^ sphxForsHeight + digit with htree
  set auth := concat ((List.range sphxForsHeight).map fun j =>
    forsNode skSeed ((treeIndex >>> j) ^^^ 1) j pkSeed layer treeAddress keypairIndex) with hauthDef
  have hauth : auth.length = 16 * sphxForsHeight := by
    rw [hauthDef, concat_length_of_forall (n := 16)]
    · simp [Nat.mul_comm]
    · simp only [List.mem_map]
      rintro _ ⟨j, -, rfl⟩
      exact forsNode_length ..
  have hblocks : ∀ y ∈ (List.range sphxForsCount).map (fun i =>
      forsSkGen skSeed pkSeed layer treeAddress keypairIndex
          (i * 2 ^ sphxForsHeight + (base2b messageDigest sphxForsHeight sphxForsCount).getD i 0)
        ++ concat ((List.range sphxForsHeight).map fun j =>
          forsNode skSeed (((i * 2 ^ sphxForsHeight +
            (base2b messageDigest sphxForsHeight sphxForsCount).getD i 0) >>> j) ^^^ 1) j pkSeed
            layer treeAddress keypairIndex)), y.length = 16 * (sphxForsHeight + 1) := by
    simp only [List.mem_map]
    rintro _ ⟨k, -, rfl⟩
    rw [List.length_append, forsSkGen, prf_length, concat_length_of_forall (n := 16)]
    · simp; ring
    · simp only [List.mem_map]
      rintro _ ⟨j, -, rfl⟩
      exact forsNode_length ..
  have hblock := slice_concat hblocks (i := i) (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at hblock
  rw [← hdigit, ← htree, ← hauthDef] at hblock
  have hoff : i * 16 * (sphxForsHeight + 1) = i * (16 * (sphxForsHeight + 1)) := by ring
  rw [hoff]
  have hblen : (i + 1) * (16 * (sphxForsHeight + 1)) - i * (16 * (sphxForsHeight + 1)) =
      16 * (sphxForsHeight + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  -- The preimage.
  have hpre := slice_of_slice_eq hblock (c := 0) (d := 16) (by rw [hblen]; simp [sphxForsHeight])
  rw [slice_append_of_length (by simp [forsSkGen]), Nat.add_zero] at hpre
  rw [hpre]
  -- The authentication path.
  have hsib := slice_of_slice_eq hblock (c := 16) (d := 16 * (sphxForsHeight + 1)) hblen.ge
  rw [slice_append_rest (by simp [forsSkGen]) (by rw [hauth]; ring)] at hsib
  rw [hsib]
  have := merkleAuthRoot_concat pkSeed (fun h j => .forsTree layer treeAddress keypairIndex h j)
    (fun k j => forsNode skSeed j k pkSeed layer treeAddress keypairIndex) treeIndex
    sphxForsHeight (fun _ _ => forsNode_length ..)
    (fun k _ => by simp [forsNode, Nat.shiftLeft_eq, Nat.mul_comm])
  rw [← hauthDef] at this
  have hshift : treeIndex >>> sphxForsHeight = i := by
    rw [Nat.shiftRight_eq_div_pow, htree, Nat.add_comm, Nat.add_mul_div_right _ _
      (Nat.two_pow_pos _), Nat.div_eq_of_lt hdigit_lt, Nat.zero_add]
  rw [hshift] at this
  exact this

end BtcLean.Shrincs
