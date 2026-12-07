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

end BtcLean.Shrincs
