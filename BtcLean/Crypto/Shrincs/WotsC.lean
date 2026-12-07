import BtcLean.Crypto.Shrincs.Hash
import BtcLean.Crypto.Shrincs.Base2b
import BtcLean.Crypto.Shrincs.Chain
import BtcLean.Crypto.Shrincs.ShrincsError
/-!
  # WOTS+C, the stateful one-time signature

  The reference's WOTS+C functions: the chain iteration, the grinding
  search for a counter whose digest digits have the constant sum
  `WOTS_C_CONSTANT_SUM`, the verifier's check of a counter, public-key
  generation, signing, and public-key recovery from a signature. WOTS+C has
  no checksum chains; the constant sum takes their place.

  The assertion `start <= stop <= 2**WOTS_C_CHAIN_BITS - 1` of
  `wots_c_chain_iter` holds at every call for the same reason as for
  WOTS-TW: `stop` is 15 or a four-bit digit. It is not modelled.

  Checked claims:
  - `wotsCSign_length`: a WOTS+C signature is 514 bytes.
  - `wotsCChainIter_trans`: chain iteration composes.
  - `wotsCMapDigest_of_grind`: the verifier accepts the counter the signer
    found.
  - `wotsCPubkeyFromSig_wotsCSign`: when grinding succeeds, the public key
    recovered from the signature is the leaf's public key.
-/

namespace BtcLean.Shrincs

/-- `wots_c_chain_iter`: iterate the WOTS+C chain `chainIndex` of the leaf
`(nodeHeight, nodeIndex)` from position `start` to `stop`, each step `F`
under the `WotsCHash` address of that step. -/
def wotsCChainIter (node : List UInt8) (start stop : Nat) (pkSeed : List UInt8)
    (nodeHeight nodeIndex chainIndex : Nat) : List UInt8 :=
  chainSteps (fun j node => hashF pkSeed (.wotsCHash nodeHeight nodeIndex chainIndex j) node)
    node start (stop - start)

/-- `wots_c_grind_to_constant_sum`: the smallest counter below `2 ^ 16` whose
`H_grind` hash has 32 four-bit digits summing to `WOTS_C_CONSTANT_SUM`,
with those digits, or `WotsCGrindExhausted` when there is none. -/
def wotsCGrindToConstantSum (pkSeed messageDigest : List UInt8) (nodeHeight nodeIndex : Nat) :
    Except ShrincsError (Nat × List Nat) :=
  let adrs := Address.wotsCGrind nodeHeight nodeIndex
  let found := (List.range (2 ^ 16)).findSome? fun i =>
    let indexes := base2b (hGrind pkSeed adrs messageDigest i) wotsCChainBits wotsCChainCount
    if indexes.sum = wotsCConstantSum then some (i, indexes) else none
  match found with
  | some result => .ok result
  | none => .error .wotsCGrindExhausted

/-- `wots_c_map_digest`: the 32 four-bit digits of the `H_grind` hash of a
signature's counter, when they sum to `WOTS_C_CONSTANT_SUM`; otherwise
`none`. -/
def wotsCMapDigest (pkSeed messageDigest : List UInt8) (nodeHeight nodeIndex counter : Nat) :
    Option (List Nat) :=
  let hashed := hGrind pkSeed (.wotsCGrind nodeHeight nodeIndex) messageDigest counter
  let indexes := base2b hashed wotsCChainBits wotsCChainCount
  if indexes.sum = wotsCConstantSum then some indexes else none

/-- `wots_c_pubkey_gen`: the WOTS+C public key of the leaf
`(nodeHeight, nodeIndex)` in an FXMSS tree of the given shape and depth:
every chain iterated from its secret start to position 15, compressed with
`T_sf`. -/
def wotsCPubkeyGen (skSeed pkSeed : List UInt8) (nodeHeight nodeIndex : Nat)
    (treeBalanced : Bool) (treeDepth : Nat) : List UInt8 :=
  let wotsPk := (List.range wotsCChainCount).map fun i =>
    let sk := prf pkSeed skSeed (.wotsCPrf nodeHeight nodeIndex treeBalanced treeDepth i)
    wotsCChainIter sk 0 (2 ^ wotsCChainBits - 1) pkSeed nodeHeight nodeIndex i
  tSf pkSeed (.wotsCPk nodeHeight nodeIndex) (concat wotsPk)

/-- `wots_c_sign`: the grinding counter in two big-endian bytes, followed by
chain `i` iterated from its secret start to the `i`-th ground index; or
`WotsCGrindExhausted`. -/
def wotsCSign (messageDigest skSeed pkSeed : List UInt8) (nodeHeight nodeIndex : Nat)
    (treeBalanced : Bool) (treeDepth : Nat) : Except ShrincsError (List UInt8) := do
  let (counter, indexes) ← wotsCGrindToConstantSum pkSeed messageDigest nodeHeight nodeIndex
  let signature := (List.range wotsCChainCount).map fun i =>
    let sk := prf pkSeed skSeed (.wotsCPrf nodeHeight nodeIndex treeBalanced treeDepth i)
    wotsCChainIter sk 0 (indexes.getD i 0) pkSeed nodeHeight nodeIndex i
  return toBytesBE 2 counter ++ concat signature

/-- `wots_c_pubkey_from_sig`: the WOTS+C public key a signature implies, or
`none` when its counter does not give the constant sum: the `i`-th 16-byte
block after the counter iterated from the `i`-th index to position 15,
compressed with `T_sf`. -/
def wotsCPubkeyFromSig (signature messageDigest pkSeed : List UInt8)
    (nodeHeight nodeIndex : Nat) : Option (List UInt8) :=
  let counter := fromBytesBE (slice signature 0 2)
  match wotsCMapDigest pkSeed messageDigest nodeHeight nodeIndex counter with
  | none => none
  | some indexes =>
    let wotsPk := (List.range wotsCChainCount).map fun i =>
      wotsCChainIter (slice signature (2 + i * 16) (2 + (i + 1) * 16)) (indexes.getD i 0)
        (2 ^ wotsCChainBits - 1) pkSeed nodeHeight nodeIndex i
    some (tSf pkSeed (.wotsCPk nodeHeight nodeIndex) (concat wotsPk))

/-- A WOTS+C chain started from a 16-byte node ends at a 16-byte node. -/
theorem wotsCChainIter_length {node : List UInt8} (h : node.length = 16) (start stop : Nat)
    (pkSeed : List UInt8) (nodeHeight nodeIndex chainIndex : Nat) :
    (wotsCChainIter node start stop pkSeed nodeHeight nodeIndex chainIndex).length = 16 :=
  chainSteps_length _ (fun _ _ _ => hashF_length ..) node h _ _

/-- A WOTS+C signature, when signing succeeds, is `2 + WOTS_C_CHAINS_SIZE`
(514) bytes. -/
theorem wotsCSign_length {messageDigest skSeed pkSeed : List UInt8}
    {nodeHeight nodeIndex : Nat} {treeBalanced : Bool} {treeDepth : Nat} {sig : List UInt8}
    (h : wotsCSign messageDigest skSeed pkSeed nodeHeight nodeIndex treeBalanced treeDepth =
      .ok sig) : sig.length = 2 + wotsCChainsSize := by
  unfold wotsCSign at h
  cases hg : wotsCGrindToConstantSum pkSeed messageDigest nodeHeight nodeIndex with
  | error e => simp [hg] at h
  | ok r =>
    simp only [hg] at h
    cases h
    rw [List.length_append, toBytesBE_length, concat_length_of_forall (n := 16)]
    · simp [wotsCChainsSize]
    · simp only [List.mem_map, List.mem_range]
      rintro _ ⟨i, -, rfl⟩
      exact wotsCChainIter_length (prf_length ..) ..

/-- Iterating a WOTS+C chain from `start` to `mid` and then from `mid` to `stop`
ends where iterating it from `start` to `stop` does. -/
theorem wotsCChainIter_trans (node : List UInt8) {start mid stop : Nat} (h₁ : start ≤ mid)
    (h₂ : mid ≤ stop) (pkSeed : List UInt8) (nodeHeight nodeIndex chainIndex : Nat) :
    wotsCChainIter (wotsCChainIter node start mid pkSeed nodeHeight nodeIndex chainIndex) mid stop
        pkSeed nodeHeight nodeIndex chainIndex =
      wotsCChainIter node start stop pkSeed nodeHeight nodeIndex chainIndex := by
  unfold wotsCChainIter
  rw [show stop - start = (mid - start) + (stop - mid) by omega, chainSteps_add,
    show start + (mid - start) = mid by omega]

/-- A counter found by grinding is below `2 ^ 16`, and the verifier's digest map
accepts it with the same index set. -/
theorem wotsCMapDigest_of_grind {pkSeed messageDigest : List UInt8} {nodeHeight nodeIndex : Nat}
    {counter : Nat} {indexes : List Nat}
    (h : wotsCGrindToConstantSum pkSeed messageDigest nodeHeight nodeIndex =
      .ok (counter, indexes)) :
    counter < 2 ^ 16 ∧
      wotsCMapDigest pkSeed messageDigest nodeHeight nodeIndex counter = some indexes := by
  unfold wotsCGrindToConstantSum at h
  dsimp only at h
  split at h
  · rename_i r hr
    cases h
    obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some hr
    split at hfa
    · rename_i hsum
      cases hfa
      refine ⟨List.mem_range.mp ha, ?_⟩
      unfold wotsCMapDigest
      simp only [hsum, ↓reduceIte]
    · cases hfa
  · cases h

/-- Every index of an accepted WOTS+C index set, read with `getD i 0`, is at most
15. -/
theorem wotsCMapDigest_getD_le {pkSeed messageDigest : List UInt8} {nodeHeight nodeIndex : Nat}
    {counter : Nat} {indexes : List Nat}
    (h : wotsCMapDigest pkSeed messageDigest nodeHeight nodeIndex counter = some indexes)
    (i : Nat) : indexes.getD i 0 ≤ 2 ^ wotsCChainBits - 1 := by
  unfold wotsCMapDigest at h
  dsimp only at h
  split at h
  · cases h
    rw [List.getD_eq_getElem?_getD]
    cases hx : (base2b _ wotsCChainBits wotsCChainCount)[i]? with
    | none => simp
    | some x =>
      have := base2b_lt _ _ _ x (List.mem_of_getElem? hx)
      simp only [Option.getD_some]; omega
  · cases h

/-- When WOTS+C signing succeeds, the public key recovered from the signature is
the leaf's public key. -/
theorem wotsCPubkeyFromSig_wotsCSign {messageDigest skSeed pkSeed : List UInt8}
    {nodeHeight nodeIndex : Nat} {treeBalanced : Bool} {treeDepth : Nat} {sig : List UInt8}
    (h : wotsCSign messageDigest skSeed pkSeed nodeHeight nodeIndex treeBalanced treeDepth =
      .ok sig) :
    wotsCPubkeyFromSig sig messageDigest pkSeed nodeHeight nodeIndex =
      some (wotsCPubkeyGen skSeed pkSeed nodeHeight nodeIndex treeBalanced treeDepth) := by
  unfold wotsCSign at h
  cases hg : wotsCGrindToConstantSum pkSeed messageDigest nodeHeight nodeIndex with
  | error e => simp [hg] at h
  | ok r =>
    obtain ⟨counter, indexes⟩ := r
    simp only [hg] at h
    cases h
    obtain ⟨hc, hmap⟩ := wotsCMapDigest_of_grind hg
    have hlen : ∀ y ∈ (List.range wotsCChainCount).map (fun i =>
        wotsCChainIter (prf pkSeed skSeed (.wotsCPrf nodeHeight nodeIndex treeBalanced treeDepth i))
          0 (indexes.getD i 0) pkSeed nodeHeight nodeIndex i), y.length = 16 := by
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨j, -, rfl⟩
      exact wotsCChainIter_length (prf_length ..) ..
    unfold wotsCPubkeyFromSig wotsCPubkeyGen
    dsimp only
    rw [slice_append_of_length (toBytesBE_length 2 counter), fromBytesBE_toBytesBE,
      Nat.mod_eq_of_lt (by simpa using hc), hmap]
    refine congrArg (fun l => some (tSf pkSeed (.wotsCPk nodeHeight nodeIndex) (concat l))) ?_
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [slice_append_right (by simp), slice_concat hlen (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range]
    exact wotsCChainIter_trans _ (Nat.zero_le _) (wotsCMapDigest_getD_le hmap i) ..

end BtcLean.Shrincs
