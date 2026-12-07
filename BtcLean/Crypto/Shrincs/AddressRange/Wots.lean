import BtcLean.Crypto.Shrincs.WotsTw
import BtcLean.Crypto.Shrincs.WotsC
/-!
  # Address ranges: hash oracles and the WOTS functions

  `Address.toBytes_injective` makes the 22-byte address encoding injective
  on in-range addresses only. An address out of range would share its
  encoding with an in-range one (`toBytesBE` keeps the low bytes), so two
  distinct positions of the scheme could hash under the same tweak. The
  modules under `AddressRange/` prove that this does not happen on the
  scheme's inputs: every function of the scheme reads its hashes only at
  in-range addresses.

  The statement is about the functions themselves, not a separate list of
  their call sites. Each function that hashes under an address has a twin,
  named with the suffix `With`, whose body is the original's with the hash
  calls replaced by an oracle argument: `T` for the tweaked hash that `T_sl`,
  `T_sf`, `T_k`, `F`, `H` and `PRF` all compute (`tweak`), and `G` for
  `H_grind`. Two lemmas tie each twin to the scheme:

  - `_tweak`: with `tweak` and `hGrind` as the oracles, the twin is the
    original function, so the twin is a faithful copy.
  - `_congr`: under bounds on the arguments, two oracles that agree on every
    in-range address (`TweakAgree`, `GrindAgree`) give the same result.

  Together they say that the original function's result depends on the
  hashes only at in-range addresses. The bounds are threaded from caller to
  callee, and `AddressRange/Scheme.lean` discharges them at the top-level
  functions.

  This module covers the shared oracle definitions, the chain loop, WOTS-TW
  and WOTS+C. A WOTS-TW address is in range when the layer is below `2 ^ 8`,
  the tree address below `2 ^ 64` and the keypair index below `2 ^ 32`; chain
  indexes are below 35 and chain positions below 16. A WOTS+C address is in
  range when the node height is below `2 ^ 8`, the node index below `2 ^ 64`
  and the tree depth below `2 ^ 8`; chain indexes are below 32.

  Checked claims:
  - `chainSteps_congr`: a chain loop depends on its step only at the
    positions it visits.
  - `wotsTwPubkeyGenWith_congr`, `wotsTwSignWith_congr`,
    `wotsTwPubkeyFromSigWith_congr`: the WOTS-TW functions read the tweaked
    hash only at in-range addresses, given an in-range layer, tree address
    and keypair index.
  - `wotsCPubkeyGenWith_congr`, `wotsCSignWith_congr`,
    `wotsCPubkeyFromSigWith_congr`: the WOTS+C functions read the tweaked
    hash and `H_grind` only at in-range addresses, given an in-range node
    height, node index and tree depth.
  - The `_tweak` lemmas: each twin with the scheme's own hashes is the
    function it copies.
-/

namespace BtcLean.Shrincs

open BtcLean.Sha256 (sha256)

/-- A tweaked-hash oracle: a function of the public seed, an address and a
message, in the position of `T_sl`, `T_sf`, `T_k`, `F`, `H` and `PRF`. -/
abbrev TweakOracle := List UInt8 → Address → List UInt8 → List UInt8

/-- A grinding-hash oracle: a function of the public seed, an address, a
digest and a counter, in the position of `H_grind`. -/
abbrev GrindOracle := List UInt8 → Address → List UInt8 → Nat → List UInt8

/-- The tweaked hash that `T_sl`, `T_sf`, `T_k`, `F`, `H` and `PRF` all
compute: the first 16 bytes of `sha256(pk_seed ‖ 0^48 ‖ ADRS ‖ M)`. `PRF`
is the case `M = sk_seed`. -/
def tweak : TweakOracle := fun pkSeed adrs m =>
  (sha256 (pkSeed ++ zeros 48 ++ adrs.toBytes ++ m)).take 16

/-- Two tweaked-hash oracles agree at every in-range address, for every
public seed and message. -/
def TweakAgree (T T' : TweakOracle) : Prop :=
  ∀ pkSeed adrs m, adrs.InRange → T pkSeed adrs m = T' pkSeed adrs m

/-- Two grinding-hash oracles agree at every in-range address, for every
public seed, digest and counter. -/
def GrindAgree (G G' : GrindOracle) : Prop :=
  ∀ pkSeed adrs digest counter, adrs.InRange →
    G pkSeed adrs digest counter = G' pkSeed adrs digest counter

/-- Agreement of tweaked-hash oracles on in-range addresses is symmetric. -/
theorem TweakAgree.symm {T T' : TweakOracle} (h : TweakAgree T T') : TweakAgree T' T :=
  fun pkSeed adrs m ha => (h pkSeed adrs m ha).symm

/-- Agreement of grinding oracles on in-range addresses is symmetric. -/
theorem GrindAgree.symm {G G' : GrindOracle} (h : GrindAgree G G') : GrindAgree G' G :=
  fun pkSeed adrs d c ha => (h pkSeed adrs d c ha).symm

/-- A chain loop gives the same result under two steps that agree at every
position `j` with `start ≤ j < start + count`, the positions it visits. -/
theorem chainSteps_congr {step step' : Nat → List UInt8 → List UInt8} {start count : Nat}
    (h : ∀ j node, start ≤ j → j < start + count → step j node = step' j node)
    (node : List UInt8) :
    chainSteps step node start count = chainSteps step' node start count := by
  induction count generalizing node start with
  | zero => rfl
  | succ c ih =>
    simp only [chainSteps]
    rw [h _ _ le_rfl (by omega)]
    exact ih (fun j n h₁ h₂ => h j n (by omega) (by omega)) _

/-! ## WOTS-TW -/

/-- `wotsTwChainIter` with the tweaked hash `T` in place of `F`. -/
def wotsTwChainIterWith (T : TweakOracle) (node : List UInt8) (start stop : Nat)
    (pkSeed : List UInt8) (layer treeAddress keypairIndex chainIndex : Nat) : List UInt8 :=
  chainSteps (fun j node => T pkSeed (.wotsTwHash layer treeAddress keypairIndex chainIndex j) node)
    node start (stop - start)

/-- `wotsTwPubkeyGen` with the tweaked hash `T` in place of `PRF`, `F` and
`T_sl`. -/
def wotsTwPubkeyGenWith (T : TweakOracle) (skSeed pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) : List UInt8 :=
  let wotsPk := (List.range wotsTwChainCount).map fun i =>
    let sk := T pkSeed (.wotsTwPrf layer treeAddress keypairIndex i) skSeed
    wotsTwChainIterWith T sk 0 (2 ^ wotsTwChainBits - 1) pkSeed layer treeAddress keypairIndex i
  T pkSeed (.wotsTwPk layer treeAddress keypairIndex) (concat wotsPk)

/-- `wotsTwSign` with the tweaked hash `T` in place of `PRF` and `F`. -/
def wotsTwSignWith (T : TweakOracle) (message skSeed pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) : List UInt8 :=
  let indexes := wotsTwMessageToIndexes message
  concat <| (List.range wotsTwChainCount).map fun i =>
    let sk := T pkSeed (.wotsTwPrf layer treeAddress keypairIndex i) skSeed
    wotsTwChainIterWith T sk 0 (indexes.getD i 0) pkSeed layer treeAddress keypairIndex i

/-- `wotsTwPubkeyFromSig` with the tweaked hash `T` in place of `F` and
`T_sl`. -/
def wotsTwPubkeyFromSigWith (T : TweakOracle) (signature message pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) : List UInt8 :=
  let indexes := wotsTwMessageToIndexes message
  let wotsPk := (List.range wotsTwChainCount).map fun i =>
    wotsTwChainIterWith T (slice signature (i * 16) ((i + 1) * 16)) (indexes.getD i 0)
      (2 ^ wotsTwChainBits - 1) pkSeed layer treeAddress keypairIndex i
  T pkSeed (.wotsTwPk layer treeAddress keypairIndex) (concat wotsPk)

/-- With `tweak` as the oracle, `wotsTwPubkeyGenWith` is `wotsTwPubkeyGen`. -/
theorem wotsTwPubkeyGenWith_tweak (skSeed pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) :
    wotsTwPubkeyGenWith tweak skSeed pkSeed layer treeAddress keypairIndex =
      wotsTwPubkeyGen skSeed pkSeed layer treeAddress keypairIndex := rfl

/-- With `tweak` as the oracle, `wotsTwSignWith` is `wotsTwSign`. -/
theorem wotsTwSignWith_tweak (message skSeed pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) :
    wotsTwSignWith tweak message skSeed pkSeed layer treeAddress keypairIndex =
      wotsTwSign message skSeed pkSeed layer treeAddress keypairIndex := rfl

/-- With `tweak` as the oracle, `wotsTwPubkeyFromSigWith` is
`wotsTwPubkeyFromSig`. -/
theorem wotsTwPubkeyFromSigWith_tweak (signature message pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) :
    wotsTwPubkeyFromSigWith tweak signature message pkSeed layer treeAddress keypairIndex =
      wotsTwPubkeyFromSig signature message pkSeed layer treeAddress keypairIndex := rfl

/-- A WOTS-TW chain stopping at `stop < 2 ^ 32`, for a layer below `2 ^ 8`, a
tree address below `2 ^ 64`, and keypair and chain indexes below `2 ^ 32`,
gives the same result under two tweaked-hash oracles that agree on in-range
addresses. -/
theorem wotsTwChainIterWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (node : List UInt8) {start stop : Nat} (pkSeed : List UInt8)
    {layer treeAddress keypairIndex chainIndex : Nat} (hl : layer < 2 ^ 8)
    (ht : treeAddress < 2 ^ 64) (hk : keypairIndex < 2 ^ 32) (hc : chainIndex < 2 ^ 32)
    (hs : stop < 2 ^ 32) :
    wotsTwChainIterWith T node start stop pkSeed layer treeAddress keypairIndex chainIndex =
      wotsTwChainIterWith T' node start stop pkSeed layer treeAddress keypairIndex chainIndex :=
  chainSteps_congr (fun _ _ h₁ h₂ => hT _ _ _ (by simp only [Address.InRange]; omega)) node

/-- WOTS-TW public-key generation, for a layer below `2 ^ 8`, a tree address
below `2 ^ 64` and a keypair index below `2 ^ 32`, gives the same key under
two tweaked-hash oracles that agree on in-range addresses. -/
theorem wotsTwPubkeyGenWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (skSeed pkSeed : List UInt8) {layer treeAddress keypairIndex : Nat} (hl : layer < 2 ^ 8)
    (ht : treeAddress < 2 ^ 64) (hk : keypairIndex < 2 ^ 32) :
    wotsTwPubkeyGenWith T skSeed pkSeed layer treeAddress keypairIndex =
      wotsTwPubkeyGenWith T' skSeed pkSeed layer treeAddress keypairIndex := by
  unfold wotsTwPubkeyGenWith
  rw [hT _ _ _ (by simp only [Address.InRange]; omega)]
  congr 2
  apply List.map_congr_left
  intro i hi
  have hi : i < 35 := List.mem_range.mp hi
  rw [hT _ _ _ (by simp only [Address.InRange]; omega),
    wotsTwChainIterWith_congr hT _ _ hl ht hk (by omega) (by simp [wotsTwChainBits])]

/-- WOTS-TW signing, for a layer below `2 ^ 8`, a tree address below `2 ^ 64`
and a keypair index below `2 ^ 32`, gives the same signature under two
tweaked-hash oracles that agree on in-range addresses. -/
theorem wotsTwSignWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (message skSeed pkSeed : List UInt8) {layer treeAddress keypairIndex : Nat}
    (hl : layer < 2 ^ 8) (ht : treeAddress < 2 ^ 64) (hk : keypairIndex < 2 ^ 32) :
    wotsTwSignWith T message skSeed pkSeed layer treeAddress keypairIndex =
      wotsTwSignWith T' message skSeed pkSeed layer treeAddress keypairIndex := by
  unfold wotsTwSignWith
  dsimp only
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi : i < 35 := List.mem_range.mp hi
  have hidx := wotsTwMessageToIndexes_getD_le message i
  simp only [wotsTwChainBits] at hidx
  rw [hT _ _ _ (by simp only [Address.InRange]; omega),
    wotsTwChainIterWith_congr hT _ _ hl ht hk (by omega) (by omega)]

/-- WOTS-TW public-key recovery, for a layer below `2 ^ 8`, a tree address
below `2 ^ 64` and a keypair index below `2 ^ 32`, gives the same key under
two tweaked-hash oracles that agree on in-range addresses. -/
theorem wotsTwPubkeyFromSigWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (signature message pkSeed : List UInt8) {layer treeAddress keypairIndex : Nat}
    (hl : layer < 2 ^ 8) (ht : treeAddress < 2 ^ 64) (hk : keypairIndex < 2 ^ 32) :
    wotsTwPubkeyFromSigWith T signature message pkSeed layer treeAddress keypairIndex =
      wotsTwPubkeyFromSigWith T' signature message pkSeed layer treeAddress keypairIndex := by
  unfold wotsTwPubkeyFromSigWith
  rw [hT _ _ _ (by simp only [Address.InRange]; omega)]
  congr 2
  apply List.map_congr_left
  intro i hi
  have hi : i < 35 := List.mem_range.mp hi
  exact wotsTwChainIterWith_congr hT _ _ hl ht hk (by omega) (by simp [wotsTwChainBits])

/-! ## WOTS+C -/

/-- `wotsCChainIter` with the tweaked hash `T` in place of `F`. -/
def wotsCChainIterWith (T : TweakOracle) (node : List UInt8) (start stop : Nat)
    (pkSeed : List UInt8) (nodeHeight nodeIndex chainIndex : Nat) : List UInt8 :=
  chainSteps (fun j node => T pkSeed (.wotsCHash nodeHeight nodeIndex chainIndex j) node)
    node start (stop - start)

/-- `wotsCGrindToConstantSum` with the grinding oracle `G` in place of
`H_grind`. -/
def wotsCGrindToConstantSumWith (G : GrindOracle) (pkSeed messageDigest : List UInt8)
    (nodeHeight nodeIndex : Nat) : Except ShrincsError (Nat × List Nat) :=
  let adrs := Address.wotsCGrind nodeHeight nodeIndex
  let found := (List.range (2 ^ 16)).findSome? fun i =>
    let indexes := base2b (G pkSeed adrs messageDigest i) wotsCChainBits wotsCChainCount
    if indexes.sum = wotsCConstantSum then some (i, indexes) else none
  match found with
  | some result => .ok result
  | none => .error .wotsCGrindExhausted

/-- `wotsCMapDigest` with the grinding oracle `G` in place of `H_grind`. -/
def wotsCMapDigestWith (G : GrindOracle) (pkSeed messageDigest : List UInt8)
    (nodeHeight nodeIndex counter : Nat) : Option (List Nat) :=
  let hashed := G pkSeed (.wotsCGrind nodeHeight nodeIndex) messageDigest counter
  let indexes := base2b hashed wotsCChainBits wotsCChainCount
  if indexes.sum = wotsCConstantSum then some indexes else none

/-- `wotsCPubkeyGen` with the tweaked hash `T` in place of `PRF`, `F` and
`T_sf`. -/
def wotsCPubkeyGenWith (T : TweakOracle) (skSeed pkSeed : List UInt8)
    (nodeHeight nodeIndex : Nat) (treeBalanced : Bool) (treeDepth : Nat) : List UInt8 :=
  let wotsPk := (List.range wotsCChainCount).map fun i =>
    let sk := T pkSeed (.wotsCPrf nodeHeight nodeIndex treeBalanced treeDepth i) skSeed
    wotsCChainIterWith T sk 0 (2 ^ wotsCChainBits - 1) pkSeed nodeHeight nodeIndex i
  T pkSeed (.wotsCPk nodeHeight nodeIndex) (concat wotsPk)

/-- `wotsCSign` with the tweaked hash `T` in place of `PRF` and `F`, and the
grinding oracle `G` in place of `H_grind`. -/
def wotsCSignWith (T : TweakOracle) (G : GrindOracle) (messageDigest skSeed pkSeed : List UInt8)
    (nodeHeight nodeIndex : Nat) (treeBalanced : Bool) (treeDepth : Nat) :
    Except ShrincsError (List UInt8) := do
  let (counter, indexes) ← wotsCGrindToConstantSumWith G pkSeed messageDigest nodeHeight nodeIndex
  let signature := (List.range wotsCChainCount).map fun i =>
    let sk := T pkSeed (.wotsCPrf nodeHeight nodeIndex treeBalanced treeDepth i) skSeed
    wotsCChainIterWith T sk 0 (indexes.getD i 0) pkSeed nodeHeight nodeIndex i
  return toBytesBE 2 counter ++ concat signature

/-- `wotsCPubkeyFromSig` with the tweaked hash `T` in place of `F` and `T_sf`,
and the grinding oracle `G` in place of `H_grind`. -/
def wotsCPubkeyFromSigWith (T : TweakOracle) (G : GrindOracle)
    (signature messageDigest pkSeed : List UInt8) (nodeHeight nodeIndex : Nat) :
    Option (List UInt8) :=
  let counter := fromBytesBE (slice signature 0 2)
  match wotsCMapDigestWith G pkSeed messageDigest nodeHeight nodeIndex counter with
  | none => none
  | some indexes =>
    let wotsPk := (List.range wotsCChainCount).map fun i =>
      wotsCChainIterWith T (slice signature (2 + i * 16) (2 + (i + 1) * 16)) (indexes.getD i 0)
        (2 ^ wotsCChainBits - 1) pkSeed nodeHeight nodeIndex i
    some (T pkSeed (.wotsCPk nodeHeight nodeIndex) (concat wotsPk))

/-- With `tweak` as the oracle, `wotsCPubkeyGenWith` is `wotsCPubkeyGen`. -/
theorem wotsCPubkeyGenWith_tweak (skSeed pkSeed : List UInt8) (nodeHeight nodeIndex : Nat)
    (treeBalanced : Bool) (treeDepth : Nat) :
    wotsCPubkeyGenWith tweak skSeed pkSeed nodeHeight nodeIndex treeBalanced treeDepth =
      wotsCPubkeyGen skSeed pkSeed nodeHeight nodeIndex treeBalanced treeDepth := rfl

/-- With `hGrind` as the oracle, `wotsCGrindToConstantSumWith` is
`wotsCGrindToConstantSum`. -/
theorem wotsCGrindToConstantSumWith_hGrind (pkSeed messageDigest : List UInt8)
    (nodeHeight nodeIndex : Nat) :
    wotsCGrindToConstantSumWith hGrind pkSeed messageDigest nodeHeight nodeIndex =
      wotsCGrindToConstantSum pkSeed messageDigest nodeHeight nodeIndex := by
  unfold wotsCGrindToConstantSumWith wotsCGrindToConstantSum
  dsimp only
  generalize List.findSome? _ (List.range (2 ^ 16)) = found
  cases found <;> rfl

/-- With `hGrind` as the oracle, `wotsCMapDigestWith` is `wotsCMapDigest`. -/
theorem wotsCMapDigestWith_hGrind (pkSeed messageDigest : List UInt8)
    (nodeHeight nodeIndex counter : Nat) :
    wotsCMapDigestWith hGrind pkSeed messageDigest nodeHeight nodeIndex counter =
      wotsCMapDigest pkSeed messageDigest nodeHeight nodeIndex counter := rfl

/-- With `tweak` and `hGrind` as the oracles, `wotsCSignWith` is `wotsCSign`. -/
theorem wotsCSignWith_tweak (messageDigest skSeed pkSeed : List UInt8)
    (nodeHeight nodeIndex : Nat) (treeBalanced : Bool) (treeDepth : Nat) :
    wotsCSignWith tweak hGrind messageDigest skSeed pkSeed nodeHeight nodeIndex treeBalanced
        treeDepth =
      wotsCSign messageDigest skSeed pkSeed nodeHeight nodeIndex treeBalanced treeDepth := by
  unfold wotsCSignWith wotsCSign
  rw [wotsCGrindToConstantSumWith_hGrind]
  cases wotsCGrindToConstantSum pkSeed messageDigest nodeHeight nodeIndex with
  | error e => rfl
  | ok r => rfl

/-- With `tweak` and `hGrind` as the oracles, `wotsCPubkeyFromSigWith` is
`wotsCPubkeyFromSig`. -/
theorem wotsCPubkeyFromSigWith_tweak (signature messageDigest pkSeed : List UInt8)
    (nodeHeight nodeIndex : Nat) :
    wotsCPubkeyFromSigWith tweak hGrind signature messageDigest pkSeed nodeHeight nodeIndex =
      wotsCPubkeyFromSig signature messageDigest pkSeed nodeHeight nodeIndex := by
  unfold wotsCPubkeyFromSigWith wotsCPubkeyFromSig
  dsimp only
  rw [wotsCMapDigestWith_hGrind]
  cases wotsCMapDigest pkSeed messageDigest nodeHeight nodeIndex
    (fromBytesBE (slice signature 0 2)) <;> rfl

/-- A WOTS+C chain stopping at `stop < 2 ^ 32`, for a node height below `2 ^ 8`,
a node index below `2 ^ 64` and a chain index below `2 ^ 32`, gives the same
result under two tweaked-hash oracles that agree on in-range addresses. -/
theorem wotsCChainIterWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (node : List UInt8) {start stop : Nat} (pkSeed : List UInt8)
    {nodeHeight nodeIndex chainIndex : Nat} (hh : nodeHeight < 2 ^ 8)
    (hi : nodeIndex < 2 ^ 64) (hc : chainIndex < 2 ^ 32) (hs : stop < 2 ^ 32) :
    wotsCChainIterWith T node start stop pkSeed nodeHeight nodeIndex chainIndex =
      wotsCChainIterWith T' node start stop pkSeed nodeHeight nodeIndex chainIndex :=
  chainSteps_congr (fun _ _ h₁ h₂ => hT _ _ _ (by simp only [Address.InRange]; omega)) node

/-- The WOTS+C grinding search, for a node height below `2 ^ 8` and a node
index below `2 ^ 64`, gives the same result under two grinding oracles that
agree on in-range addresses. -/
theorem wotsCGrindToConstantSumWith_congr {G G' : GrindOracle} (hG : GrindAgree G G')
    (pkSeed messageDigest : List UInt8) {nodeHeight nodeIndex : Nat} (hh : nodeHeight < 2 ^ 8)
    (hi : nodeIndex < 2 ^ 64) :
    wotsCGrindToConstantSumWith G pkSeed messageDigest nodeHeight nodeIndex =
      wotsCGrindToConstantSumWith G' pkSeed messageDigest nodeHeight nodeIndex := by
  have h : G pkSeed (.wotsCGrind nodeHeight nodeIndex) =
      G' pkSeed (.wotsCGrind nodeHeight nodeIndex) :=
    funext₂ fun d c => hG pkSeed _ d c (by simp only [Address.InRange]; omega)
  unfold wotsCGrindToConstantSumWith
  dsimp only
  rw [h]

/-- Every index the WOTS+C grinding search returns, read with `getD i 0`, is
below `2 ^ 4`. -/
theorem wotsCGrindToConstantSumWith_getD_lt {G : GrindOracle} {pkSeed messageDigest : List UInt8}
    {nodeHeight nodeIndex counter : Nat} {indexes : List Nat}
    (h : wotsCGrindToConstantSumWith G pkSeed messageDigest nodeHeight nodeIndex =
      .ok (counter, indexes)) (i : Nat) : indexes.getD i 0 < 2 ^ wotsCChainBits := by
  unfold wotsCGrindToConstantSumWith at h
  dsimp only at h
  split at h
  · rename_i r hr
    cases h
    obtain ⟨a, -, hfa⟩ := List.exists_of_findSome?_eq_some hr
    split at hfa
    · cases hfa
      exact base2b_getD_lt ..
    · cases hfa
  · cases h

/-- The WOTS+C digest map, for a node height below `2 ^ 8` and a node index
below `2 ^ 64`, gives the same result under two grinding oracles that agree
on in-range addresses. -/
theorem wotsCMapDigestWith_congr {G G' : GrindOracle} (hG : GrindAgree G G')
    (pkSeed messageDigest : List UInt8) {nodeHeight nodeIndex : Nat} (counter : Nat)
    (hh : nodeHeight < 2 ^ 8) (hi : nodeIndex < 2 ^ 64) :
    wotsCMapDigestWith G pkSeed messageDigest nodeHeight nodeIndex counter =
      wotsCMapDigestWith G' pkSeed messageDigest nodeHeight nodeIndex counter := by
  simp only [wotsCMapDigestWith, hG pkSeed (.wotsCGrind nodeHeight nodeIndex) messageDigest
    counter (by simp only [Address.InRange]; omega)]

/-- Every index the WOTS+C digest map accepts, read with `getD i 0`, is below
`2 ^ 4`. -/
theorem wotsCMapDigestWith_getD_lt {G : GrindOracle} {pkSeed messageDigest : List UInt8}
    {nodeHeight nodeIndex counter : Nat} {indexes : List Nat}
    (h : wotsCMapDigestWith G pkSeed messageDigest nodeHeight nodeIndex counter = some indexes)
    (i : Nat) : indexes.getD i 0 < 2 ^ wotsCChainBits := by
  unfold wotsCMapDigestWith at h
  dsimp only at h
  split at h
  · cases h
    exact base2b_getD_lt ..
  · cases h

/-- WOTS+C public-key generation, for a node height below `2 ^ 8`, a node index
below `2 ^ 64` and a tree depth below `2 ^ 8`, gives the same key under two
tweaked-hash oracles that agree on in-range addresses. -/
theorem wotsCPubkeyGenWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (skSeed pkSeed : List UInt8) {nodeHeight nodeIndex : Nat} (treeBalanced : Bool)
    {treeDepth : Nat} (hh : nodeHeight < 2 ^ 8) (hi : nodeIndex < 2 ^ 64)
    (hd : treeDepth < 2 ^ 8) :
    wotsCPubkeyGenWith T skSeed pkSeed nodeHeight nodeIndex treeBalanced treeDepth =
      wotsCPubkeyGenWith T' skSeed pkSeed nodeHeight nodeIndex treeBalanced treeDepth := by
  unfold wotsCPubkeyGenWith
  rw [hT _ _ _ (by simp only [Address.InRange]; omega)]
  congr 2
  apply List.map_congr_left
  intro i hi'
  have hi' : i < 32 := List.mem_range.mp hi'
  rw [hT _ _ _ (by simp only [Address.InRange]; omega),
    wotsCChainIterWith_congr hT _ _ hh hi (by omega) (by simp [wotsCChainBits])]

/-- WOTS+C signing, for a node height below `2 ^ 8`, a node index below
`2 ^ 64` and a tree depth below `2 ^ 8`, gives the same result under two
tweaked-hash oracles and two grinding oracles that agree on in-range
addresses. -/
theorem wotsCSignWith_congr {T T' : TweakOracle} {G G' : GrindOracle} (hT : TweakAgree T T')
    (hG : GrindAgree G G') (messageDigest skSeed pkSeed : List UInt8)
    {nodeHeight nodeIndex : Nat} (treeBalanced : Bool) {treeDepth : Nat}
    (hh : nodeHeight < 2 ^ 8) (hi : nodeIndex < 2 ^ 64) (hd : treeDepth < 2 ^ 8) :
    wotsCSignWith T G messageDigest skSeed pkSeed nodeHeight nodeIndex treeBalanced treeDepth =
      wotsCSignWith T' G' messageDigest skSeed pkSeed nodeHeight nodeIndex treeBalanced
        treeDepth := by
  unfold wotsCSignWith
  rw [wotsCGrindToConstantSumWith_congr hG _ _ hh hi]
  cases hg : wotsCGrindToConstantSumWith G' pkSeed messageDigest nodeHeight nodeIndex with
  | error e => rfl
  | ok r =>
    obtain ⟨counter, indexes⟩ := r
    simp only [bind, Except.bind, pure, Except.pure]
    refine congrArg (fun l => Except.ok (toBytesBE 2 counter ++ concat l)) ?_
    apply List.map_congr_left
    intro i hi'
    have hi' : i < 32 := List.mem_range.mp hi'
    have hidx := wotsCGrindToConstantSumWith_getD_lt hg i
    simp only [wotsCChainBits] at hidx
    rw [hT _ _ _ (by simp only [Address.InRange]; omega),
      wotsCChainIterWith_congr hT _ _ hh hi (by omega) (by omega)]

/-- WOTS+C public-key recovery, for a node height below `2 ^ 8` and a node
index below `2 ^ 64`, gives the same result under two tweaked-hash oracles
and two grinding oracles that agree on in-range addresses. -/
theorem wotsCPubkeyFromSigWith_congr {T T' : TweakOracle} {G G' : GrindOracle}
    (hT : TweakAgree T T') (hG : GrindAgree G G') (signature messageDigest pkSeed : List UInt8)
    {nodeHeight nodeIndex : Nat} (hh : nodeHeight < 2 ^ 8) (hi : nodeIndex < 2 ^ 64) :
    wotsCPubkeyFromSigWith T G signature messageDigest pkSeed nodeHeight nodeIndex =
      wotsCPubkeyFromSigWith T' G' signature messageDigest pkSeed nodeHeight nodeIndex := by
  unfold wotsCPubkeyFromSigWith
  dsimp only
  rw [wotsCMapDigestWith_congr hG _ _ _ hh hi]
  cases wotsCMapDigestWith G' pkSeed messageDigest nodeHeight nodeIndex
    (fromBytesBE (slice signature 0 2)) with
  | none => rfl
  | some indexes =>
    dsimp only
    rw [hT _ _ _ (by simp only [Address.InRange]; omega)]
    congr 3
    apply List.map_congr_left
    intro i hi'
    have hi' : i < 32 := List.mem_range.mp hi'
    exact wotsCChainIterWith_congr hT _ _ hh hi (by omega) (by simp [wotsCChainBits])

end BtcLean.Shrincs
