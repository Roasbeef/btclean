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
  - `hypertreeVerify_hypertreeSign`: a hypertree signature verifies exactly
    against the root of the top layer's XMSS tree.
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

/-- Verifying the `n + 1` remaining layers of a hypertree signature, starting
at layer `j` and found after `j` layers of bytes, recovers the root of the
top XMSS tree `0` of layer `j + n`, for a leaf index below `2 ^ 9` and a tree
index below `2 ^ (9 * n)`. -/
theorem hypertreeVerifyLoop_hypertreeSignLoop (skSeed pkSeed : List UInt8) (n : Nat) :
    ∀ (j : Nat) (message : List UInt8) (treeIndex leafIndex : Nat) (pre post : List UInt8),
      pre.length = j * sphxXmssSignatureSize → leafIndex < 2 ^ sphxXmssHeight →
      treeIndex < 2 ^ (sphxXmssHeight * n) →
      hypertreeVerifyLoop
          (pre ++ hypertreeSignLoop skSeed pkSeed j (n + 1) message treeIndex leafIndex ++ post)
          pkSeed j (n + 1) message treeIndex leafIndex =
        xmssNode skSeed 0 sphxXmssHeight pkSeed (j + n) 0 := by
  induction n with
  | zero =>
    intro j message treeIndex leafIndex pre post hpre hleaf htree
    have ht0 : treeIndex = 0 := by simpa using htree
    subst ht0
    simp only [hypertreeSignLoop, hypertreeVerifyLoop, List.append_nil]
    rw [List.append_assoc, show (j + 1) * sphxXmssSignatureSize =
        j * sphxXmssSignatureSize + sphxXmssSignatureSize by ring,
      ← hpre, slice_append_at_length rfl, slice_append_of_length (xmssSign_length ..),
      xmssPubkeyFromSig_xmssSign, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hleaf,
      Nat.add_zero]
  | succ n ih =>
    intro j message treeIndex leafIndex pre post hpre hleaf htree
    have hstep : hypertreeSignLoop skSeed pkSeed j (n + 1 + 1) message treeIndex leafIndex =
        xmssSign message skSeed leafIndex pkSeed j treeIndex ++
          hypertreeSignLoop skSeed pkSeed (j + 1) (n + 1)
            (xmssPubkeyFromSig leafIndex (xmssSign message skSeed leafIndex pkSeed j treeIndex)
              message pkSeed j treeIndex)
            (treeIndex >>> sphxXmssHeight) (treeIndex % 2 ^ sphxXmssHeight) := rfl
    rw [hstep, hypertreeVerifyLoop]
    have hslice : slice (pre ++ (xmssSign message skSeed leafIndex pkSeed j treeIndex ++
        hypertreeSignLoop skSeed pkSeed (j + 1) (n + 1)
            (xmssPubkeyFromSig leafIndex (xmssSign message skSeed leafIndex pkSeed j treeIndex)
              message pkSeed j treeIndex)
            (treeIndex >>> sphxXmssHeight) (treeIndex % 2 ^ sphxXmssHeight)) ++ post)
        (j * sphxXmssSignatureSize) ((j + 1) * sphxXmssSignatureSize) =
        xmssSign message skSeed leafIndex pkSeed j treeIndex := by
      rw [List.append_assoc, List.append_assoc, show (j + 1) * sphxXmssSignatureSize =
          j * sphxXmssSignatureSize + sphxXmssSignatureSize by ring,
        ← hpre, slice_append_at_length rfl, slice_append_of_length (xmssSign_length ..)]
    rw [hslice]
    have := ih (j + 1) (xmssPubkeyFromSig leafIndex (xmssSign message skSeed leafIndex pkSeed j
        treeIndex) message pkSeed j treeIndex) (treeIndex >>> sphxXmssHeight)
      (treeIndex % 2 ^ sphxXmssHeight) (pre ++ xmssSign message skSeed leafIndex pkSeed j treeIndex)
      post (by rw [List.length_append, xmssSign_length, hpre]; ring)
      (Nat.mod_lt _ (Nat.two_pow_pos _)) (by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
        rwa [show sphxXmssHeight * n + sphxXmssHeight = sphxXmssHeight * (n + 1) by ring])
    rw [show j + (n + 1) = j + 1 + n by ring, ← this]
    simp only [List.append_assoc]

/-- Verifying a hypertree signature for an in-range tree and leaf index against
`slRoot` returns whether `slRoot` is the root of the top layer's XMSS tree. -/
theorem hypertreeVerify_hypertreeSign (message skSeed pkSeed : List UInt8)
    {treeIndex leafIndex : Nat} (htree : treeIndex < 2 ^ sphxTreeIndexBits)
    (hleaf : leafIndex < 2 ^ sphxXmssHeight) (slRoot : List UInt8) :
    hypertreeVerify message (hypertreeSign message skSeed pkSeed treeIndex leafIndex) pkSeed
        treeIndex leafIndex slRoot =
      (xmssNode skSeed 0 sphxXmssHeight pkSeed (sphxLayerCount - 1) 0 == slRoot) := by
  obtain ⟨k, hk⟩ : ∃ k, sphxLayerCount = k + 1 := ⟨4, rfl⟩
  have hbits : sphxTreeIndexBits = sphxXmssHeight * (sphxLayerCount - 1) := rfl
  rw [hbits, hk, Nat.add_sub_cancel] at htree
  have := hypertreeVerifyLoop_hypertreeSignLoop skSeed pkSeed k 0 message
    treeIndex leafIndex [] [] (by simp) hleaf htree
  simp only [List.nil_append, List.append_nil, Nat.zero_add] at this
  unfold hypertreeVerify hypertreeSign
  rw [hk, this, Nat.add_sub_cancel]

end BtcLean.Shrincs
