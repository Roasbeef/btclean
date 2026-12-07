import BtcLean.Crypto.Shrincs.Bytes
/-!
  # SHRINCS parameters and derived constants

  The parameter set of the SHRINCS reference (`impl/shrincs.py`, sections
  "Parameters", "Derived constants", "FXMSS structure types" and "ADRS type
  flags"). Each derived constant is computed by the same formula as the
  reference, and a theorem pins its value, so a change to a formula that
  moves a value fails the build.

  Python's `n.bit_length()` is `bitLength`: `0` for `0`, otherwise one more
  than the base-2 logarithm.

  Checked claims:
  - `wotsTwChainCount_eq`: WOTS-TW uses 35 chains (32 message, 3 checksum).
  - `wotsCChainCount_eq`, `wotsCConstantSum_eq`: WOTS+C uses 32 chains whose
    indexes sum to 240.
  - `shrincsSlSignatureSize_eq`: a stateless signature is 5,777 bytes.
  - `shrincsSfSignatureSizeMin_eq`, `shrincsSfSignatureSizeMax_eq`: a
    stateful signature is 548 to 4,619 bytes.
  - `bxmssMaxDepth_le_fxmssIndexBits`, `shrincsSfSignatureSizeMax_lt`: the
    two module-level assertions of the reference hold.
  - The remaining `_eq` theorems pin every other derived constant.
-/

namespace BtcLean.Shrincs

/-- Python's `n.bit_length()`: the number of bits in the binary form of `n`,
`0` for `n = 0`. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- `WOTS_C_CHAIN_BITS`: bits per WOTS+C chain index. -/
def wotsCChainBits : Nat := 4
/-- `WOTS_TW_CHAIN_BITS`: bits per WOTS-TW chain index. -/
def wotsTwChainBits : Nat := 4
/-- `SPHX_LAYER_COUNT`: the number of hypertree layers. -/
def sphxLayerCount : Nat := 5
/-- `SPHX_XMSS_HEIGHT`: the height of each hypertree XMSS tree. -/
def sphxXmssHeight : Nat := 9
/-- `SPHX_FORS_HEIGHT`: the height of each FORS tree. -/
def sphxForsHeight : Nat := 13
/-- `SPHX_FORS_COUNT`: the number of FORS trees. -/
def sphxForsCount : Nat := 10
/-- `FXMSS_HEIGHT`: the height of the FXMSS tree's coordinate system. -/
def fxmssHeight : Nat := 255
/-- `BXMSS_MAX_DEPTH`: the largest supported depth of a balanced FXMSS tree. -/
def bxmssMaxDepth : Nat := 64
/-- `FXMSS_INDEX_BITS`: the widest FXMSS leaf index, in bits. -/
def fxmssIndexBits : Nat := 64
/-- `STATELESS_SIGNATURE_BUDGET` (informational): stateless signatures per key. -/
def statelessSignatureBudget : Nat := 2 ^ 40
/-- `SHRINCS_SECURITY_BITS` (informational): the target security level. -/
def shrincsSecurityBits : Nat := 128

/-- `WOTS_TW_CHAIN_COUNT1`: WOTS-TW chains that encode the 128-bit message. -/
def wotsTwChainCount1 : Nat := ceilDiv 128 wotsTwChainBits
/-- `WOTS_TW_CHECKSUM_MAX`: the largest WOTS-TW checksum. -/
def wotsTwChecksumMax : Nat := wotsTwChainCount1 * (2 ^ wotsTwChainBits - 1)
/-- `WOTS_TW_CHAIN_COUNT2`: WOTS-TW chains that encode the checksum. -/
def wotsTwChainCount2 : Nat := ceilDiv (bitLength wotsTwChecksumMax) wotsTwChainBits
/-- `WOTS_TW_CHAIN_COUNT`: all WOTS-TW chains. -/
def wotsTwChainCount : Nat := wotsTwChainCount1 + wotsTwChainCount2
/-- `WOTS_TW_CHAINS_SIZE`: the bytes of a WOTS-TW signature. -/
def wotsTwChainsSize : Nat := wotsTwChainCount * 16
/-- `WOTS_C_CHAIN_COUNT`: all WOTS+C chains. -/
def wotsCChainCount : Nat := ceilDiv 128 wotsCChainBits
/-- `WOTS_C_CHAINS_SIZE`: the bytes of the chain part of a WOTS+C signature. -/
def wotsCChainsSize : Nat := wotsCChainCount * 16
/-- `WOTS_C_CONSTANT_SUM`: the sum every WOTS+C index set must have. -/
def wotsCConstantSum : Nat :=
  ceilDiv ((wotsCChainCount - 1) * (2 ^ wotsCChainBits - 1)
    + 2 ^ wotsCChainBits - 2 ^ (wotsCChainBits * wotsCChainCount - 128)) 2
/-- `SPHX_XMSS_SIGNATURE_SIZE`: the bytes of one hypertree XMSS signature. -/
def sphxXmssSignatureSize : Nat := wotsTwChainsSize + 16 * sphxXmssHeight
/-- `HYPERTREE_SIGNATURE_SIZE`: the bytes of a hypertree signature. -/
def hypertreeSignatureSize : Nat := sphxLayerCount * sphxXmssSignatureSize
/-- `FXMSS_SIGNATURE_SIZE_MIN`: the bytes of the shortest FXMSS signature. -/
def fxmssSignatureSizeMin : Nat := 2 + wotsCChainsSize + 16
/-- `FXMSS_SIGNATURE_SIZE_MAX`: the bytes of the longest FXMSS signature. -/
def fxmssSignatureSizeMax : Nat := 2 + wotsCChainsSize + 16 * fxmssHeight
/-- `SHRINCS_SF_SIGNATURE_SIZE_MIN`: the bytes of the shortest stateful
signature. -/
def shrincsSfSignatureSizeMin : Nat := 1 + 16 + 1 + fxmssSignatureSizeMin
/-- `SHRINCS_SF_SIGNATURE_SIZE_MAX`: the bytes of the longest stateful
signature. -/
def shrincsSfSignatureSizeMax : Nat := 1 + 16 + 8 + fxmssSignatureSizeMax
/-- `FORS_DIGEST_SIZE`: the bytes of the FORS message digest. -/
def forsDigestSize : Nat := ceilDiv (sphxForsCount * sphxForsHeight) 8
/-- `FORS_SIGNATURE_SIZE`: the bytes of a FORS signature. -/
def forsSignatureSize : Nat := 16 * sphxForsCount * (sphxForsHeight + 1)
/-- `SPHX_TREE_INDEX_BITS`: the bits of a bottom-layer XMSS tree index. -/
def sphxTreeIndexBits : Nat := sphxXmssHeight * (sphxLayerCount - 1)
/-- `SPHX_DIGEST_TREE_INDEX_SIZE`: the digest bytes the tree index is read from. -/
def sphxDigestTreeIndexSize : Nat := ceilDiv sphxTreeIndexBits 8
/-- `SPHX_DIGEST_LEAF_INDEX_SIZE`: the digest bytes the leaf index is read from. -/
def sphxDigestLeafIndexSize : Nat := ceilDiv sphxXmssHeight 8
/-- `SPHX_DIGEST_PREFIX_SIZE`: the digest bytes the stateless path reads. -/
def sphxDigestPrefixSize : Nat :=
  forsDigestSize + sphxDigestTreeIndexSize + sphxDigestLeafIndexSize
/-- `SPHX_SIGNATURE_SIZE`: the bytes of an SLH-DSA signature. -/
def sphxSignatureSize : Nat := 16 + forsSignatureSize + hypertreeSignatureSize
/-- `SHRINCS_SL_SIGNATURE_SIZE`: the bytes of a stateless SHRINCS signature. -/
def shrincsSlSignatureSize : Nat := 1 + sphxSignatureSize

/-- `FXMSS_SHAPE_UNBALANCED`: the shape byte of an unbalanced FXMSS tree. -/
def fxmssShapeUnbalanced : Nat := 0
/-- `FXMSS_SHAPE_BALANCED`: the shape byte of a balanced FXMSS tree. -/
def fxmssShapeBalanced : Nat := 1

/-- `SL_WOTS_TW_HASH`: the address type of a WOTS-TW chain step. -/
def slWotsTwHash : Nat := 0
/-- `SL_WOTS_TW_PK`: the address type of a WOTS-TW public-key compression. -/
def slWotsTwPk : Nat := 1
/-- `SL_XMSS_TREE`: the address type of an XMSS tree node. -/
def slXmssTree : Nat := 2
/-- `SL_FORS_TREE`: the address type of a FORS tree node. -/
def slForsTree : Nat := 3
/-- `SL_FORS_ROOTS`: the address type of the FORS root compression. -/
def slForsRoots : Nat := 4
/-- `SL_WOTS_TW_PRF`: the address type of a WOTS-TW secret derivation. -/
def slWotsTwPrf : Nat := 5
/-- `SL_FORS_PRF`: the address type of a FORS secret derivation. -/
def slForsPrf : Nat := 6
/-- `SF_WOTS_C_HASH`: the address type of a WOTS+C chain step. -/
def sfWotsCHash : Nat := 16
/-- `SF_WOTS_C_PK`: the address type of a WOTS+C public-key compression. -/
def sfWotsCPk : Nat := 17
/-- `SF_FXMSS_TREE`: the address type of an FXMSS tree node. -/
def sfFxmssTree : Nat := 18
/-- `SF_WOTS_C_PRF`: the address type of a WOTS+C secret derivation. -/
def sfWotsCPrf : Nat := 21
/-- `SF_WOTS_C_GRIND`: the address type of the WOTS+C grinding hash. -/
def sfWotsCGrind : Nat := 22

/-- The WOTS-TW checksum takes at most 480, a 9-bit number. -/
theorem wotsTwChecksumMax_eq : wotsTwChecksumMax = 480 ∧ bitLength wotsTwChecksumMax = 9 := by
  decide
/-- WOTS-TW uses 32 message chains and 3 checksum chains, 35 in all, whose
signature is 560 bytes. -/
theorem wotsTwChainCount_eq : wotsTwChainCount1 = 32 ∧ wotsTwChainCount2 = 3 ∧
    wotsTwChainCount = 35 ∧ wotsTwChainsSize = 560 := by decide
/-- WOTS+C uses 32 chains whose signature part is 512 bytes. -/
theorem wotsCChainCount_eq : wotsCChainCount = 32 ∧ wotsCChainsSize = 512 := by decide
/-- Every WOTS+C index set sums to 240. -/
theorem wotsCConstantSum_eq : wotsCConstantSum = 240 := by decide
/-- An XMSS signature in the hypertree is 704 bytes and a hypertree signature
3,520 bytes. -/
theorem hypertreeSignatureSize_eq : sphxXmssSignatureSize = 704 ∧
    hypertreeSignatureSize = 3520 := by decide
/-- FXMSS signatures are 530 to 4,594 bytes. -/
theorem fxmssSignatureSize_eq : fxmssSignatureSizeMin = 530 ∧
    fxmssSignatureSizeMax = 4594 := by decide
/-- The shortest stateful signature is 548 bytes. -/
theorem shrincsSfSignatureSizeMin_eq : shrincsSfSignatureSizeMin = 548 := by decide
/-- The longest stateful signature is 4,619 bytes. -/
theorem shrincsSfSignatureSizeMax_eq : shrincsSfSignatureSizeMax = 4619 := by decide
/-- The FORS digest is 17 bytes and a FORS signature 2,240 bytes. -/
theorem forsSize_eq : forsDigestSize = 17 ∧ forsSignatureSize = 2240 := by decide
/-- The stateless digest reads a 36-bit tree index from 5 bytes and a leaf
index from 2 bytes, so its first 24 bytes are used. -/
theorem sphxDigest_eq : sphxTreeIndexBits = 36 ∧ sphxDigestTreeIndexSize = 5 ∧
    sphxDigestLeafIndexSize = 2 ∧ sphxDigestPrefixSize = 24 := by decide
/-- An SLH-DSA signature is 5,776 bytes. -/
theorem sphxSignatureSize_eq : sphxSignatureSize = 5776 := by decide
/-- A stateless SHRINCS signature is 5,777 bytes. -/
theorem shrincsSlSignatureSize_eq : shrincsSlSignatureSize = 5777 := by decide

/-- The reference's assertion `BXMSS_MAX_DEPTH <= FXMSS_INDEX_BITS` holds. -/
theorem bxmssMaxDepth_le_fxmssIndexBits : bxmssMaxDepth ≤ fxmssIndexBits := by decide
/-- The reference's assertion that the longest stateful signature is shorter
than a stateless one holds. -/
theorem shrincsSfSignatureSizeMax_lt : shrincsSfSignatureSizeMax < shrincsSlSignatureSize := by
  decide

end BtcLean.Shrincs
