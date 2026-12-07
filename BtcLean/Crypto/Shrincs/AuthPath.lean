import BtcLean.Crypto.Shrincs.Hash
/-!
  # Climbing a Merkle authentication path

  The verification loops of `xmss_pubkey_from_sig`, `fors_pubkey_from_sig`
  and `fxmss_pubkey_from_sig` in the reference share one shape: starting
  from a leaf `node` at index `leafIndex`, for each level `k` take the 16-byte
  sibling `auth[16k : 16(k + 1)]`, and hash the pair under the parent's
  address, with the sibling on the left when bit `k` of the index is set.
  The parent of level `k` has height `k + 1` and index `leafIndex >> (k + 1)`
  in each of the three trees; only the address constructor differs, so it is
  the `parent` argument here.

  This is the one place the transcription factors a loop the reference
  writes out three times. The FXMSS loop tests `ancestor_index % 2 == 0`
  with the branches swapped and builds the parent index as
  `ancestor_index >> 1`, where `ancestor_index = leaf_index >> level`; both
  are the same tests and values as here. The FORS loop slices siblings from
  the whole signature at `signature_offset + 16 * (j + 1)`; its caller passes
  the tree's sibling block as `auth`, and a slice of that block is the same
  bytes.
-/

namespace BtcLean.Shrincs

/-- Climb `levels` levels of a Merkle authentication path from `node` at index
`leafIndex`: at level `k` the sibling is `auth[16k : 16(k + 1)]`, the parent's
address is `parent (k + 1) (leafIndex >>> (k + 1))`, and the sibling goes on
the left exactly when bit `k` of `leafIndex` is set. -/
def merkleAuthRoot (pkSeed : List UInt8) (parent : Nat → Nat → Address) (leafIndex : Nat)
    (auth node : List UInt8) (levels : Nat) : List UInt8 :=
  (List.range levels).foldl (fun node k =>
    let adrs := parent (k + 1) (leafIndex >>> (k + 1))
    let sibling := slice auth (k * 16) ((k + 1) * 16)
    if (leafIndex >>> k) % 2 = 1 then hashH pkSeed adrs (sibling ++ node)
    else hashH pkSeed adrs (node ++ sibling)) node

end BtcLean.Shrincs
