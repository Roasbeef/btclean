import BtcLean.Crypto.Shrincs.Hypertree
import BtcLean.Crypto.Shrincs.Fors
/-!
  # SLH-DSA, the stateless path

  The reference's SLH-DSA functions (SLH-DSA Algorithms 22 and 24 with the
  SHRINCS message hash): deriving the FORS digest and the tree and leaf
  indexes from the message, signing, and verification. Both sign and verify
  prefix the message with `0x00 ‖ len(ctx) ‖ ctx`.

  The context is at most 255 bytes; for a longer context the reference
  raises in `len(ctx).to_bytes(1)`, and here the length byte is reduced
  modulo 256. `shrincsVerify` rejects a longer context before calling
  `slhDsaVerify`, so verification never reaches that case.

  Checked claims:
  - `slhDsaSign_length`: an SLH-DSA signature is 5,776 bytes.
  - `slhDsaVerify_slhDsaSign`: an SLH-DSA signature verifies under the root of
    the signer's top XMSS tree.
-/

namespace BtcLean.Shrincs

/-- `slh_dsa_digest_message`: from `H_msg_sl`, the first `FORS_DIGEST_SIZE`
bytes as the FORS digest, the next 5 bytes as a 36-bit tree index, and the
next 2 bytes as a 9-bit leaf index (each big-endian, reduced modulo its
range). -/
def slhDsaDigestMessage (r pkSeed slRoot message : List UInt8) : List UInt8 × Nat × Nat :=
  let digest := hMsgSl r pkSeed slRoot message
  let forsDigest := digest.take forsDigestSize
  let treeIndexDigest := slice digest forsDigestSize (forsDigestSize + sphxDigestTreeIndexSize)
  let leafIndexDigest :=
    slice digest (forsDigestSize + sphxDigestTreeIndexSize) sphxDigestPrefixSize
  (forsDigest, fromBytesBE treeIndexDigest % 2 ^ sphxTreeIndexBits,
    fromBytesBE leafIndexDigest % 2 ^ sphxXmssHeight)

/-- The context prefix `0x00 ‖ len(ctx) ‖ ctx` that SLH-DSA and the stateful
path put before the message. -/
def contextPrefix (ctx : List UInt8) : List UInt8 := toBytesBE 1 0 ++ toBytesBE 1 ctx.length ++ ctx

/-- `slh_dsa_sign`: the randomizer `R`, the FORS signature of the message's
digest, and the hypertree signature of the FORS public key. With `optRand =
none` the randomizer uses `pkSeed` in its place (the deterministic variant). -/
def slhDsaSign (message ctx skSeed skPrf pkSeed slRoot : List UInt8)
    (optRand : Option (List UInt8)) : List UInt8 :=
  let contextualizedMsg := contextPrefix ctx ++ message
  let optRand := optRand.getD pkSeed
  let r := prfMsgSl skPrf optRand contextualizedMsg
  let (forsDigest, treeIndex, leafIndex) := slhDsaDigestMessage r pkSeed slRoot contextualizedMsg
  let forsSignature := forsSign forsDigest skSeed pkSeed 0 treeIndex leafIndex
  let forsPubkey := forsPubkeyFromSig forsSignature forsDigest pkSeed 0 treeIndex leafIndex
  let hypertreeSignature := hypertreeSign forsPubkey skSeed pkSeed treeIndex leafIndex
  r ++ forsSignature ++ hypertreeSignature

/-- `slh_dsa_verify`: `false` unless the signature has `SPHX_SIGNATURE_SIZE`
bytes; otherwise whether the hypertree root recovered from it equals
`slRoot`. -/
def slhDsaVerify (message signature ctx pkSeed slRoot : List UInt8) : Bool :=
  let contextualizedMsg := contextPrefix ctx ++ message
  if signature.length ≠ sphxSignatureSize then false
  else
    let r := slice signature 0 16
    let forsSignature := slice signature 16 (16 + forsSignatureSize)
    let hypertreeSignature := slice signature (16 + forsSignatureSize) sphxSignatureSize
    let (forsDigest, treeIndex, leafIndex) :=
      slhDsaDigestMessage r pkSeed slRoot contextualizedMsg
    let forsPubkey := forsPubkeyFromSig forsSignature forsDigest pkSeed 0 treeIndex leafIndex
    hypertreeVerify forsPubkey hypertreeSignature pkSeed treeIndex leafIndex slRoot

/-- An SLH-DSA signature is `SPHX_SIGNATURE_SIZE` (5,776) bytes. -/
theorem slhDsaSign_length (message ctx skSeed skPrf pkSeed slRoot : List UInt8)
    (optRand : Option (List UInt8)) :
    (slhDsaSign message ctx skSeed skPrf pkSeed slRoot optRand).length = sphxSignatureSize := by
  simp [slhDsaSign, forsSign_length, hypertreeSign_length, sphxSignatureSize]; omega

/-- The tree index the message digest selects is below
`2 ^ SPHX_TREE_INDEX_BITS`, and the leaf index below `2 ^ SPHX_XMSS_HEIGHT`. -/
theorem slhDsaDigestMessage_lt {r pkSeed slRoot message forsDigest : List UInt8}
    {treeIndex leafIndex : Nat}
    (h : slhDsaDigestMessage r pkSeed slRoot message = (forsDigest, treeIndex, leafIndex)) :
    treeIndex < 2 ^ sphxTreeIndexBits ∧ leafIndex < 2 ^ sphxXmssHeight := by
  unfold slhDsaDigestMessage at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- For any 16-byte randomizer `R`, the bytes `R`, then the FORS signature of
the digest of `R`, the context and the message, then the hypertree
signature of the FORS public key, are a valid SLH-DSA signature under
`slRoot`, when `slRoot` is the root of the top XMSS tree. -/
theorem slhDsaVerify_append {message ctx skSeed pkSeed slRoot R : List UInt8}
    (hR : R.length = 16)
    (hroot : slRoot = xmssNode skSeed 0 sphxXmssHeight pkSeed (sphxLayerCount - 1) 0) :
    slhDsaVerify message
      (R ++ forsSign (slhDsaDigestMessage R pkSeed slRoot (contextPrefix ctx ++ message)).1 skSeed
          pkSeed 0 (slhDsaDigestMessage R pkSeed slRoot (contextPrefix ctx ++ message)).2.1
          (slhDsaDigestMessage R pkSeed slRoot (contextPrefix ctx ++ message)).2.2 ++
        hypertreeSign (forsPubkeyFromSig
            (forsSign (slhDsaDigestMessage R pkSeed slRoot (contextPrefix ctx ++ message)).1 skSeed
              pkSeed 0 (slhDsaDigestMessage R pkSeed slRoot (contextPrefix ctx ++ message)).2.1
              (slhDsaDigestMessage R pkSeed slRoot (contextPrefix ctx ++ message)).2.2)
            (slhDsaDigestMessage R pkSeed slRoot (contextPrefix ctx ++ message)).1 pkSeed 0
            (slhDsaDigestMessage R pkSeed slRoot (contextPrefix ctx ++ message)).2.1
            (slhDsaDigestMessage R pkSeed slRoot (contextPrefix ctx ++ message)).2.2)
          skSeed pkSeed (slhDsaDigestMessage R pkSeed slRoot (contextPrefix ctx ++ message)).2.1
          (slhDsaDigestMessage R pkSeed slRoot (contextPrefix ctx ++ message)).2.2)
      ctx pkSeed slRoot = true := by
  generalize hD : slhDsaDigestMessage R pkSeed slRoot (contextPrefix ctx ++ message) = D
  obtain ⟨forsDigest, treeIndex, leafIndex⟩ := D
  obtain ⟨htree, hleaf⟩ := slhDsaDigestMessage_lt hD
  dsimp only
  have hF := forsSign_length forsDigest skSeed pkSeed 0 treeIndex leafIndex
  generalize forsSign forsDigest skSeed pkSeed 0 treeIndex leafIndex = F at hF ⊢
  have hH := hypertreeSign_length (forsPubkeyFromSig F forsDigest pkSeed 0 treeIndex leafIndex)
    skSeed pkSeed treeIndex leafIndex
  unfold slhDsaVerify
  dsimp only
  have hlen : (R ++ F ++ hypertreeSign (forsPubkeyFromSig F forsDigest pkSeed 0 treeIndex leafIndex)
      skSeed pkSeed treeIndex leafIndex).length = sphxSignatureSize := by
    simp only [List.length_append, hR, hF, hH, sphxSignatureSize]
  rw [ite_eq_right (by simpa using hlen), List.append_assoc, slice_append_of_length hR,
    slice_append_at_length hR, slice_append_of_length hF, ← List.append_assoc,
    slice_append_rest (by simp [hR, hF])
      (by simp only [hH, sphxSignatureSize]), hD]
  dsimp only
  rw [hypertreeVerify_hypertreeSign _ _ _ htree hleaf, hroot, beq_self_eq_true]

/-- An SLH-DSA signature verifies, for every message, context and randomizer,
under the `slRoot` that is the root of the top XMSS tree of `skSeed` and
`pkSeed`. -/
theorem slhDsaVerify_slhDsaSign (message ctx skSeed skPrf pkSeed slRoot : List UInt8)
    (optRand : Option (List UInt8))
    (hroot : slRoot = xmssNode skSeed 0 sphxXmssHeight pkSeed (sphxLayerCount - 1) 0) :
    slhDsaVerify message (slhDsaSign message ctx skSeed skPrf pkSeed slRoot optRand) ctx pkSeed
      slRoot = true := by
  unfold slhDsaSign
  dsimp only
  exact slhDsaVerify_append (prfMsgSl_length ..) hroot

end BtcLean.Shrincs
