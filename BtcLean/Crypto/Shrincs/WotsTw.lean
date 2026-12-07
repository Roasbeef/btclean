import BtcLean.Crypto.Shrincs.Hash
import BtcLean.Crypto.Shrincs.Base2b
import BtcLean.Crypto.Shrincs.Chain
/-!
  # WOTS-TW, the stateless one-time signature

  The reference's WOTS-TW functions (SLH-DSA Algorithms 5 to 8): the chain
  iteration, the checksummed message map, public-key generation, signing,
  and public-key recovery from a signature.

  The reference asserts `start <= stop <= 2**WOTS_TW_CHAIN_BITS - 1` in
  `wots_tw_chain_iter`. Every call passes `stop = 15` or a chain index from
  `wots_tw_message_to_indexes`, and every such index is below `16` (each
  message digit is four bits and each checksum digit is reduced modulo
  `16`), so the assertion holds at every call and is not modelled.

  The reference fills `checksum_indexes[WOTS_TW_CHAIN_COUNT2 - 1 - i]` with
  the `i`-th least significant four-bit digit of the checksum; here position
  `p` is computed directly as the digit `WOTS_TW_CHAIN_COUNT2 - 1 - p`, the
  same list. `wots_tw_message_to_indexes_alt`, the reference's alternative
  FIPS 205 formulation, is not transcribed.

  Checked claims:
  - `wotsTwSign_length`: a WOTS-TW signature is 560 bytes.
  - `wotsTwMessageToIndexes_getD_le`: every chain index is at most 15, so the
    reference's chain-iteration assertion holds at every call.
  - `wotsTwChainIter_trans`: chain iteration composes.
  - `wotsTwPubkeyFromSig_wotsTwSign`: the public key recovered from a
    signature on a message is the keypair's public key.
-/

namespace BtcLean.Shrincs

/-- `wots_tw_chain_iter`: iterate the WOTS-TW chain `chainIndex` of the keypair
`keypairIndex` in the XMSS tree `(layer, treeAddress)` from position `start`
to `stop`, each step `F` under the `WotsTwHash` address of that step. -/
def wotsTwChainIter (node : List UInt8) (start stop : Nat) (pkSeed : List UInt8)
    (layer treeAddress keypairIndex chainIndex : Nat) : List UInt8 :=
  chainSteps (fun j node =>
    hashF pkSeed (.wotsTwHash layer treeAddress keypairIndex chainIndex j) node)
    node start (stop - start)

/-- `wots_tw_message_to_indexes`: the 32 four-bit digits of a 16-byte message
followed by the 3 four-bit digits, most significant first, of the checksum
`WOTS_TW_CHECKSUM_MAX - sum(digits)`. -/
def wotsTwMessageToIndexes (message : List UInt8) : List Nat :=
  let msgIndexes := base2b message wotsTwChainBits wotsTwChainCount1
  let checksum := wotsTwChecksumMax - msgIndexes.sum
  let checksumIndexes := (List.range wotsTwChainCount2).map fun p =>
    (checksum >>> (wotsTwChainBits * (wotsTwChainCount2 - 1 - p))) % 2 ^ wotsTwChainBits
  msgIndexes ++ checksumIndexes

/-- `wots_tw_pubkey_gen`: the WOTS-TW public key of keypair `keypairIndex` in
the XMSS tree `(layer, treeAddress)`: every chain iterated from its secret
start to position 15, compressed with `T_sl`. -/
def wotsTwPubkeyGen (skSeed pkSeed : List UInt8) (layer treeAddress keypairIndex : Nat) :
    List UInt8 :=
  let wotsPk := (List.range wotsTwChainCount).map fun i =>
    let sk := prf pkSeed skSeed (.wotsTwPrf layer treeAddress keypairIndex i)
    wotsTwChainIter sk 0 (2 ^ wotsTwChainBits - 1) pkSeed layer treeAddress keypairIndex i
  tSl pkSeed (.wotsTwPk layer treeAddress keypairIndex) (concat wotsPk)

/-- `wots_tw_sign`: the WOTS-TW signature of a 16-byte message: chain `i`
iterated from its secret start to the message's `i`-th index. -/
def wotsTwSign (message skSeed pkSeed : List UInt8) (layer treeAddress keypairIndex : Nat) :
    List UInt8 :=
  let indexes := wotsTwMessageToIndexes message
  concat <| (List.range wotsTwChainCount).map fun i =>
    let sk := prf pkSeed skSeed (.wotsTwPrf layer treeAddress keypairIndex i)
    wotsTwChainIter sk 0 (indexes.getD i 0) pkSeed layer treeAddress keypairIndex i

/-- `wots_tw_pubkey_from_sig`: the WOTS-TW public key a signature implies:
the `i`-th 16-byte block iterated from the message's `i`-th index to
position 15, compressed with `T_sl`. -/
def wotsTwPubkeyFromSig (signature message pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) : List UInt8 :=
  let indexes := wotsTwMessageToIndexes message
  let wotsPk := (List.range wotsTwChainCount).map fun i =>
    wotsTwChainIter (slice signature (i * 16) ((i + 1) * 16)) (indexes.getD i 0)
      (2 ^ wotsTwChainBits - 1) pkSeed layer treeAddress keypairIndex i
  tSl pkSeed (.wotsTwPk layer treeAddress keypairIndex) (concat wotsPk)

/-- A WOTS-TW chain started from a 16-byte node ends at a 16-byte node. -/
theorem wotsTwChainIter_length {node : List UInt8} (h : node.length = 16) (start stop : Nat)
    (pkSeed : List UInt8) (layer treeAddress keypairIndex chainIndex : Nat) :
    (wotsTwChainIter node start stop pkSeed layer treeAddress keypairIndex chainIndex).length
      = 16 :=
  chainSteps_length _ (fun _ _ _ => hashF_length ..) node h _ _

/-- A WOTS-TW signature is `WOTS_TW_CHAINS_SIZE` (560) bytes. -/
theorem wotsTwSign_length (message skSeed pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) :
    (wotsTwSign message skSeed pkSeed layer treeAddress keypairIndex).length =
      wotsTwChainsSize := by
  rw [wotsTwSign, concat_length_of_forall (n := 16)]
  · simp [wotsTwChainsSize]
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨i, -, rfl⟩
    exact wotsTwChainIter_length (prf_length ..) ..

/-- Every WOTS-TW chain index, read with `getD i 0`, is at most 15. -/
theorem wotsTwMessageToIndexes_getD_le (message : List UInt8) (i : Nat) :
    (wotsTwMessageToIndexes message).getD i 0 ≤ 2 ^ wotsTwChainBits - 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (wotsTwMessageToIndexes message)[i]? with
  | none => simp
  | some x =>
    have hx := List.mem_of_getElem? h
    simp only [wotsTwMessageToIndexes, List.mem_append, List.mem_map, List.mem_range] at hx
    simp only [Option.getD_some]
    rcases hx with hx | ⟨p, -, rfl⟩
    · have := base2b_lt _ _ _ x hx; omega
    · have := Nat.mod_lt (wotsTwChecksumMax - (base2b message wotsTwChainBits
        wotsTwChainCount1).sum >>> (wotsTwChainBits * (wotsTwChainCount2 - 1 - p)))
        (Nat.two_pow_pos wotsTwChainBits)
      omega

/-- Iterating a WOTS-TW chain from `start` to `mid` and then from `mid` to `stop`
ends where iterating it from `start` to `stop` does. -/
theorem wotsTwChainIter_trans (node : List UInt8) {start mid stop : Nat} (h₁ : start ≤ mid)
    (h₂ : mid ≤ stop) (pkSeed : List UInt8) (layer treeAddress keypairIndex chainIndex : Nat) :
    wotsTwChainIter (wotsTwChainIter node start mid pkSeed layer treeAddress keypairIndex
        chainIndex) mid stop pkSeed layer treeAddress keypairIndex chainIndex =
      wotsTwChainIter node start stop pkSeed layer treeAddress keypairIndex chainIndex := by
  unfold wotsTwChainIter
  rw [show stop - start = (mid - start) + (stop - mid) by omega, chainSteps_add,
    show start + (mid - start) = mid by omega]

/-- The public key recovered from the WOTS-TW signature of any message is the
keypair's public key. -/
theorem wotsTwPubkeyFromSig_wotsTwSign (message skSeed pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) :
    wotsTwPubkeyFromSig (wotsTwSign message skSeed pkSeed layer treeAddress keypairIndex)
        message pkSeed layer treeAddress keypairIndex =
      wotsTwPubkeyGen skSeed pkSeed layer treeAddress keypairIndex := by
  unfold wotsTwPubkeyFromSig wotsTwPubkeyGen wotsTwSign
  dsimp only
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [slice_concat (n := 16) (by
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨j, -, rfl⟩
      exact wotsTwChainIter_length (prf_length ..) ..) (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range]
  exact wotsTwChainIter_trans _ (Nat.zero_le _) (wotsTwMessageToIndexes_getD_le _ _) ..

end BtcLean.Shrincs
