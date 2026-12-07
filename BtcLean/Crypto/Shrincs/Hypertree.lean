import BtcLean.Crypto.Shrincs.Xmss
/-!
  # The hypertree

  The reference's `hypertree_sign` and `hypertree_verify` (SLH-DSA
  Algorithms 12 and 13). The reference's loop over the layers carries the
  message, tree index and leaf index from one layer to the next; here the
  loop is a recursion on the number of layers left, with the layer number
  `j` counting up, and the carried values as arguments.

  Checked claims:
  - `hypertreeSign_length`: a hypertree signature is 3,520 bytes.
-/

namespace BtcLean.Shrincs

/-- The layer loop of `hypertree_sign`, from layer `j` with `remaining`
layers left: sign the message with XMSS, recover that tree's root as the
next layer's message, and move to the parent tree. -/
def hypertreeSignLoop (skSeed pkSeed : List UInt8) (j : Nat) :
    (remaining : Nat) → (message : List UInt8) → (treeIndex leafIndex : Nat) → List UInt8
  | 0, _, _, _ => []
  | remaining + 1, message, treeIndex, leafIndex =>
    let layerSig := xmssSign message skSeed leafIndex pkSeed j treeIndex
    let message := xmssPubkeyFromSig leafIndex layerSig message pkSeed j treeIndex
    layerSig ++ hypertreeSignLoop skSeed pkSeed (j + 1) remaining message
      (treeIndex >>> sphxXmssHeight) (treeIndex % 2 ^ sphxXmssHeight)

/-- `hypertree_sign`: the XMSS signatures of the `SPHX_LAYER_COUNT` layers,
bottom first, each signing the root of the tree below. -/
def hypertreeSign (message skSeed pkSeed : List UInt8) (treeIndex leafIndex : Nat) :
    List UInt8 :=
  hypertreeSignLoop skSeed pkSeed 0 sphxLayerCount message treeIndex leafIndex

/-- The layer loop of `hypertree_verify`, from layer `j` with `remaining`
layers left: recover the root of layer `j`'s tree from its slice of the
signature and carry it up; return the last root. -/
def hypertreeVerifyLoop (signature pkSeed : List UInt8) (j : Nat) :
    (remaining : Nat) → (message : List UInt8) → (treeIndex leafIndex : Nat) → List UInt8
  | 0, message, _, _ => message
  | remaining + 1, message, treeIndex, leafIndex =>
    let layerSig := slice signature (j * sphxXmssSignatureSize) ((j + 1) * sphxXmssSignatureSize)
    let message := xmssPubkeyFromSig leafIndex layerSig message pkSeed j treeIndex
    hypertreeVerifyLoop signature pkSeed (j + 1) remaining message
      (treeIndex >>> sphxXmssHeight) (treeIndex % 2 ^ sphxXmssHeight)

/-- `hypertree_verify`: whether the root recovered through all
`SPHX_LAYER_COUNT` layers equals `slRoot`. -/
def hypertreeVerify (message signature pkSeed : List UInt8) (treeIndex leafIndex : Nat)
    (slRoot : List UInt8) : Bool :=
  hypertreeVerifyLoop signature pkSeed 0 sphxLayerCount message treeIndex leafIndex == slRoot

/-- The layer loop produces 704 bytes per remaining layer. -/
theorem hypertreeSignLoop_length (skSeed pkSeed : List UInt8) (j remaining : Nat)
    (message : List UInt8) (treeIndex leafIndex : Nat) :
    (hypertreeSignLoop skSeed pkSeed j remaining message treeIndex leafIndex).length =
      remaining * sphxXmssSignatureSize := by
  induction remaining generalizing j message treeIndex leafIndex with
  | zero => simp [hypertreeSignLoop]
  | succ n ih => simp only [hypertreeSignLoop, List.length_append, xmssSign_length, ih]; ring

/-- A hypertree signature is `HYPERTREE_SIGNATURE_SIZE` (3,520) bytes. -/
theorem hypertreeSign_length (message skSeed pkSeed : List UInt8) (treeIndex leafIndex : Nat) :
    (hypertreeSign message skSeed pkSeed treeIndex leafIndex).length = hypertreeSignatureSize := by
  simp [hypertreeSign, hypertreeSignLoop_length, hypertreeSignatureSize]

end BtcLean.Shrincs
