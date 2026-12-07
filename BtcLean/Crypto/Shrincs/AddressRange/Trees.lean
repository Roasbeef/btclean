import BtcLean.Crypto.Shrincs.AddressRange.Wots
import BtcLean.Crypto.Shrincs.Hypertree
import BtcLean.Crypto.Shrincs.Fors
import BtcLean.Crypto.Shrincs.Fxmss
/-!
  # Address ranges: the trees

  The oracle twins (see `AddressRange/Wots.lean`) of the authentication-path
  climb, the XMSS, FORS and FXMSS tree functions, and the hypertree loops,
  with the lemmas that each twin is the original under the scheme's hashes
  and reads its oracles only at in-range addresses.

  The tree recursions thread an index bound from a node to its children. In
  the XMSS and FORS trees the bound is `(nodeIndex + 1) * 2 ^ nodeHeight ≤
  2 ^ 32`: it holds for both children whenever it holds for the parent, and
  it puts every index and height below `2 ^ 32`. In the FXMSS tree the node
  height is at most `FXMSS_HEIGHT = 255` and the node's depth
  `255 - nodeHeight` at most the tree depth; in a balanced tree of depth at
  most `BXMSS_MAX_DEPTH = 64` the index is below `2 ^ depth`, so below
  `2 ^ 64`, and in an unbalanced tree every index is 0 or 1. On the signing
  side these bounds hold for the root and for the authentication-path
  siblings `(leafIndex >>> j) ^^^ 1`; on the verifying side the parents
  `leafIndex >>> (k + 1)` never exceed the leaf index, and the FXMSS parent
  heights `leafHeight + k + 1` never exceed 255.

  Checked claims:
  - `merkleAuthRootWith_congr`: the authentication-path climb reads the
    tweaked hash only at the parent addresses it visits.
  - `xmssNodeWith_congr`, `xmssSignWith_congr`, `xmssPubkeyFromSigWith_congr`:
    the XMSS functions read the tweaked hash only at in-range addresses.
  - `forsNodeWith_congr`, `forsSignWith_congr`, `forsPubkeyFromSigWith_congr`:
    the FORS functions read the tweaked hash only at in-range addresses.
  - `fxmssNodeWith_congr`, `fxmssSignWith_congr`,
    `fxmssPubkeyFromSigWith_congr`: the FXMSS functions read the tweaked hash
    and `H_grind` only at in-range addresses, for a node in the tree (signing)
    or a leaf height at most 255 and an index below `2 ^ 64` (verifying).
  - `hypertreeSignWith_congr`, `hypertreeVerifyWith_congr`: the hypertree
    functions read the tweaked hash only at in-range addresses.
  - The `_tweak` lemmas: each twin with the scheme's own hashes is the
    function it copies.
-/

namespace BtcLean.Shrincs

/-! ## Index arithmetic -/

/-- The sibling `(k >>> j) ^^^ 1` of the ancestor at height `j < n` of a leaf
`k < 2 ^ n` is below `2 ^ (n - j)`. -/
theorem sibling_lt {k n j : Nat} (hk : k < 2 ^ n) (hj : j < n) :
    (k >>> j) ^^^ 1 < 2 ^ (n - j) := by
  have h1 : k >>> j < 2 ^ (n - j) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      Nat.sub_add_cancel hj.le]
    exact hk
  exact Nat.xor_lt_two_pow h1 (Nat.one_lt_two_pow (by omega))

/-- The sibling `(k >>> j) ^^^ 1` at height `j < n` of a leaf `k < 2 ^ n`
satisfies the tree-node bound `(index + 1) * 2 ^ j ≤ 2 ^ n`. -/
theorem sibling_succ_mul_le {k n j : Nat} (hk : k < 2 ^ n) (hj : j < n) :
    (((k >>> j) ^^^ 1) + 1) * 2 ^ j ≤ 2 ^ n :=
  calc (((k >>> j) ^^^ 1) + 1) * 2 ^ j ≤ 2 ^ (n - j) * 2 ^ j :=
        Nat.mul_le_mul_right _ (sibling_lt hk hj)
    _ = 2 ^ n := by rw [← Nat.pow_add, Nat.sub_add_cancel hj.le]

/-- When a node satisfies `(nodeIndex + 1) * 2 ^ (c + 1) ≤ 2 ^ 32`, its index
and height are below `2 ^ 32`, and both children `2 * nodeIndex` and
`2 * nodeIndex + 1` satisfy the bound at height `c`. -/
theorem node_bound_succ {nodeIndex c : Nat} (h : (nodeIndex + 1) * 2 ^ (c + 1) ≤ 2 ^ 32) :
    nodeIndex < 2 ^ 32 ∧ c + 1 < 2 ^ 32 ∧ (nodeIndex * 2 + 1) * 2 ^ c ≤ 2 ^ 32 ∧
      (nodeIndex * 2 + 1 + 1) * 2 ^ c ≤ 2 ^ 32 := by
  have e : (nodeIndex * 2 + 1 + 1) * 2 ^ c = (nodeIndex + 1) * 2 ^ (c + 1) := by ring
  refine ⟨?_, ?_, ?_, e ▸ h⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) h)
  · exact lt_of_lt_of_le Nat.lt_two_pow_self
      (le_trans (Nat.le_mul_of_pos_left _ (by omega)) h)
  · exact le_trans (Nat.mul_le_mul_right _ (by omega)) (e ▸ h)

/-! ## The authentication-path climb -/

/-- A left fold gives the same result under two step functions that agree on
every element of the list. -/
theorem foldl_congr_of_mem {α β : Type} {f g : α → β → α} :
    ∀ (l : List β) (a : α), (∀ a b, b ∈ l → f a b = g a b) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h a b (by simp)]
    exact foldl_congr_of_mem l _ fun a b hb => h a b (by simp [hb])

/-- `merkleAuthRoot` with the tweaked hash `T` in place of `H`. -/
def merkleAuthRootWith (T : TweakOracle) (pkSeed : List UInt8) (parent : Nat → Nat → Address)
    (leafIndex : Nat) (auth node : List UInt8) (levels : Nat) : List UInt8 :=
  (List.range levels).foldl (fun node k =>
    let adrs := parent (k + 1) (leafIndex >>> (k + 1))
    let sibling := slice auth (k * 16) ((k + 1) * 16)
    if (leafIndex >>> k) % 2 = 1 then T pkSeed adrs (sibling ++ node)
    else T pkSeed adrs (node ++ sibling)) node

/-- With `tweak` as the oracle, `merkleAuthRootWith` is `merkleAuthRoot`. -/
theorem merkleAuthRootWith_tweak (pkSeed : List UInt8) (parent : Nat → Nat → Address)
    (leafIndex : Nat) (auth node : List UInt8) (levels : Nat) :
    merkleAuthRootWith tweak pkSeed parent leafIndex auth node levels =
      merkleAuthRoot pkSeed parent leafIndex auth node levels := rfl

/-- Climbing an authentication path gives the same root under two tweaked-hash
oracles that agree on in-range addresses, when every parent address it visits,
`parent (k + 1) (leafIndex >>> (k + 1))` for `k < levels`, is in range. -/
theorem merkleAuthRootWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (pkSeed : List UInt8) (parent : Nat → Nat → Address) (leafIndex : Nat)
    (auth node : List UInt8) (levels : Nat)
    (hp : ∀ k < levels, (parent (k + 1) (leafIndex >>> (k + 1))).InRange) :
    merkleAuthRootWith T pkSeed parent leafIndex auth node levels =
      merkleAuthRootWith T' pkSeed parent leafIndex auth node levels := by
  unfold merkleAuthRootWith
  refine foldl_congr_of_mem _ _ fun a k hk => ?_
  have h := hp k (List.mem_range.mp hk)
  dsimp only
  split <;> exact hT _ _ _ h

/-! ## XMSS -/

/-- `xmssNode` with the tweaked hash `T` in place of `H` and the WOTS-TW
hashes. -/
def xmssNodeWith (T : TweakOracle) (skSeed : List UInt8) (nodeIndex nodeHeight : Nat)
    (pkSeed : List UInt8) (layer treeAddress : Nat) : List UInt8 :=
  match nodeHeight with
  | 0 => wotsTwPubkeyGenWith T skSeed pkSeed layer treeAddress nodeIndex
  | childHeight + 1 =>
    let lchildIndex := nodeIndex <<< 1
    let lchild := xmssNodeWith T skSeed lchildIndex childHeight pkSeed layer treeAddress
    let rchild := xmssNodeWith T skSeed (lchildIndex + 1) childHeight pkSeed layer treeAddress
    T pkSeed (.xmssTree layer treeAddress (childHeight + 1) nodeIndex) (lchild ++ rchild)

/-- `xmssSign` with the tweaked hash `T` in place of the WOTS-TW hashes and
`H`. -/
def xmssSignWith (T : TweakOracle) (message skSeed : List UInt8) (keypairIndex : Nat)
    (pkSeed : List UInt8) (layer treeAddress : Nat) : List UInt8 :=
  wotsTwSignWith T message skSeed pkSeed layer treeAddress keypairIndex
    ++ concat ((List.range sphxXmssHeight).map fun j =>
      xmssNodeWith T skSeed ((keypairIndex >>> j) ^^^ 1) j pkSeed layer treeAddress)

/-- `xmssPubkeyFromSig` with the tweaked hash `T` in place of the WOTS-TW
hashes and `H`. -/
def xmssPubkeyFromSigWith (T : TweakOracle) (keypairIndex : Nat)
    (signature message pkSeed : List UInt8) (layer treeAddress : Nat) : List UInt8 :=
  let wotsSig := slice signature 0 wotsTwChainsSize
  let xmssAuth := slice signature wotsTwChainsSize sphxXmssSignatureSize
  let node := wotsTwPubkeyFromSigWith T wotsSig message pkSeed layer treeAddress keypairIndex
  merkleAuthRootWith T pkSeed (fun h i => .xmssTree layer treeAddress h i) keypairIndex xmssAuth
    node sphxXmssHeight

/-- With `tweak` as the oracle, `xmssNodeWith` is `xmssNode`. -/
theorem xmssNodeWith_tweak (skSeed : List UInt8) (nodeIndex nodeHeight : Nat)
    (pkSeed : List UInt8) (layer treeAddress : Nat) :
    xmssNodeWith tweak skSeed nodeIndex nodeHeight pkSeed layer treeAddress =
      xmssNode skSeed nodeIndex nodeHeight pkSeed layer treeAddress := by
  induction nodeHeight generalizing nodeIndex with
  | zero => rfl
  | succ c ih => simp only [xmssNodeWith, xmssNode, ih]; rfl

/-- With `tweak` as the oracle, `xmssSignWith` is `xmssSign`. -/
theorem xmssSignWith_tweak (message skSeed : List UInt8) (keypairIndex : Nat)
    (pkSeed : List UInt8) (layer treeAddress : Nat) :
    xmssSignWith tweak message skSeed keypairIndex pkSeed layer treeAddress =
      xmssSign message skSeed keypairIndex pkSeed layer treeAddress := by
  simp only [xmssSignWith, xmssSign, xmssNodeWith_tweak, wotsTwSignWith_tweak]

/-- With `tweak` as the oracle, `xmssPubkeyFromSigWith` is `xmssPubkeyFromSig`. -/
theorem xmssPubkeyFromSigWith_tweak (keypairIndex : Nat) (signature message pkSeed : List UInt8)
    (layer treeAddress : Nat) :
    xmssPubkeyFromSigWith tweak keypairIndex signature message pkSeed layer treeAddress =
      xmssPubkeyFromSig keypairIndex signature message pkSeed layer treeAddress := rfl

/-- An XMSS node with `(nodeIndex + 1) * 2 ^ nodeHeight ≤ 2 ^ 32`, in a layer
below `2 ^ 8` and a tree address below `2 ^ 64`, is the same under two
tweaked-hash oracles that agree on in-range addresses. -/
theorem xmssNodeWith_congr {T T' : TweakOracle} (hT : TweakAgree T T') (skSeed : List UInt8)
    {nodeIndex nodeHeight : Nat} (pkSeed : List UInt8) {layer treeAddress : Nat}
    (hl : layer < 2 ^ 8) (ht : treeAddress < 2 ^ 64)
    (hi : (nodeIndex + 1) * 2 ^ nodeHeight ≤ 2 ^ 32) :
    xmssNodeWith T skSeed nodeIndex nodeHeight pkSeed layer treeAddress =
      xmssNodeWith T' skSeed nodeIndex nodeHeight pkSeed layer treeAddress := by
  induction nodeHeight generalizing nodeIndex with
  | zero =>
    simp only [pow_zero, mul_one] at hi
    exact wotsTwPubkeyGenWith_congr hT _ _ hl ht (by omega)
  | succ c ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := node_bound_succ hi
    simp only [xmssNodeWith, Nat.shiftLeft_eq, pow_one]
    rw [ih h₃, ih h₄, hT _ _ _ (by simp only [Address.InRange]; omega)]

/-- XMSS signing with a keypair index below `2 ^ 9`, in a layer below `2 ^ 8`
and a tree address below `2 ^ 64`, gives the same signature under two
tweaked-hash oracles that agree on in-range addresses. -/
theorem xmssSignWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (message skSeed : List UInt8) {keypairIndex : Nat} (pkSeed : List UInt8)
    {layer treeAddress : Nat} (hl : layer < 2 ^ 8) (ht : treeAddress < 2 ^ 64)
    (hk : keypairIndex < 2 ^ sphxXmssHeight) :
    xmssSignWith T message skSeed keypairIndex pkSeed layer treeAddress =
      xmssSignWith T' message skSeed keypairIndex pkSeed layer treeAddress := by
  unfold xmssSignWith
  simp only [sphxXmssHeight] at hk
  rw [wotsTwSignWith_congr hT _ _ _ hl ht (by omega)]
  congr 2
  apply List.map_congr_left
  intro j hj
  have hj : j < 9 := List.mem_range.mp hj
  exact xmssNodeWith_congr hT _ _ hl ht
    (le_trans (sibling_succ_mul_le hk hj) (Nat.pow_le_pow_right (by omega) (show 9 ≤ 32 by omega)))

/-- XMSS root recovery with a keypair index below `2 ^ 32`, in a layer below
`2 ^ 8` and a tree address below `2 ^ 64`, gives the same root under two
tweaked-hash oracles that agree on in-range addresses. -/
theorem xmssPubkeyFromSigWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    {keypairIndex : Nat} (signature message pkSeed : List UInt8) {layer treeAddress : Nat}
    (hl : layer < 2 ^ 8) (ht : treeAddress < 2 ^ 64) (hk : keypairIndex < 2 ^ 32) :
    xmssPubkeyFromSigWith T keypairIndex signature message pkSeed layer treeAddress =
      xmssPubkeyFromSigWith T' keypairIndex signature message pkSeed layer treeAddress := by
  unfold xmssPubkeyFromSigWith
  dsimp only
  rw [wotsTwPubkeyFromSigWith_congr hT _ _ _ hl ht hk]
  refine merkleAuthRootWith_congr hT _ _ _ _ _ _ fun k hk' => ?_
  have := Nat.shiftRight_le keypairIndex (k + 1)
  simp only [sphxXmssHeight] at hk'
  simp only [Address.InRange]
  omega

/-! ## FORS -/

/-- `forsSkGen` with the tweaked hash `T` in place of `PRF`. -/
def forsSkGenWith (T : TweakOracle) (skSeed pkSeed : List UInt8)
    (layer treeAddress keypairIndex nodeIndex : Nat) : List UInt8 :=
  T pkSeed (.forsPrf layer treeAddress keypairIndex nodeIndex) skSeed

/-- `forsNode` with the tweaked hash `T` in place of `PRF`, `F` and `H`. -/
def forsNodeWith (T : TweakOracle) (skSeed : List UInt8) (nodeIndex nodeHeight : Nat)
    (pkSeed : List UInt8) (layer treeAddress keypairIndex : Nat) : List UInt8 :=
  match nodeHeight with
  | 0 =>
    let preimage := forsSkGenWith T skSeed pkSeed layer treeAddress keypairIndex nodeIndex
    T pkSeed (.forsTree layer treeAddress keypairIndex 0 nodeIndex) preimage
  | childHeight + 1 =>
    let lchildIndex := nodeIndex <<< 1
    let lchild :=
      forsNodeWith T skSeed lchildIndex childHeight pkSeed layer treeAddress keypairIndex
    let rchild :=
      forsNodeWith T skSeed (lchildIndex + 1) childHeight pkSeed layer treeAddress keypairIndex
    T pkSeed (.forsTree layer treeAddress keypairIndex (childHeight + 1) nodeIndex)
      (lchild ++ rchild)

/-- `forsSign` with the tweaked hash `T` in place of `PRF`, `F` and `H`. -/
def forsSignWith (T : TweakOracle) (messageDigest skSeed pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) : List UInt8 :=
  let indexSet := base2b messageDigest sphxForsHeight sphxForsCount
  concat <| (List.range sphxForsCount).map fun i =>
    let treeIndex := i * 2 ^ sphxForsHeight + indexSet.getD i 0
    forsSkGenWith T skSeed pkSeed layer treeAddress keypairIndex treeIndex
      ++ concat ((List.range sphxForsHeight).map fun j =>
        forsNodeWith T skSeed ((treeIndex >>> j) ^^^ 1) j pkSeed layer treeAddress keypairIndex)

/-- `forsPubkeyFromSig` with the tweaked hash `T` in place of `F`, `H` and
`T_k`. -/
def forsPubkeyFromSigWith (T : TweakOracle) (signature messageDigest pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) : List UInt8 :=
  let indexSet := base2b messageDigest sphxForsHeight sphxForsCount
  let roots := (List.range sphxForsCount).map fun i =>
    let signatureOffset := i * 16 * (sphxForsHeight + 1)
    let preimage := slice signature signatureOffset (signatureOffset + 16)
    let treeIndex := i * 2 ^ sphxForsHeight + indexSet.getD i 0
    let node := T pkSeed (.forsTree layer treeAddress keypairIndex 0 treeIndex) preimage
    let auth := slice signature (signatureOffset + 16)
      (signatureOffset + 16 * (sphxForsHeight + 1))
    merkleAuthRootWith T pkSeed (fun h j => .forsTree layer treeAddress keypairIndex h j)
      treeIndex auth node sphxForsHeight
  T pkSeed (.forsRoots layer treeAddress keypairIndex) (concat roots)

/-- With `tweak` as the oracle, `forsNodeWith` is `forsNode`. -/
theorem forsNodeWith_tweak (skSeed : List UInt8) (nodeIndex nodeHeight : Nat)
    (pkSeed : List UInt8) (layer treeAddress keypairIndex : Nat) :
    forsNodeWith tweak skSeed nodeIndex nodeHeight pkSeed layer treeAddress keypairIndex =
      forsNode skSeed nodeIndex nodeHeight pkSeed layer treeAddress keypairIndex := by
  induction nodeHeight generalizing nodeIndex with
  | zero => rfl
  | succ c ih => simp only [forsNodeWith, forsNode, ih]; rfl

/-- With `tweak` as the oracle, `forsSignWith` is `forsSign`. -/
theorem forsSignWith_tweak (messageDigest skSeed pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) :
    forsSignWith tweak messageDigest skSeed pkSeed layer treeAddress keypairIndex =
      forsSign messageDigest skSeed pkSeed layer treeAddress keypairIndex := by
  simp only [forsSignWith, forsSign, forsNodeWith_tweak]; rfl

/-- With `tweak` as the oracle, `forsPubkeyFromSigWith` is `forsPubkeyFromSig`. -/
theorem forsPubkeyFromSigWith_tweak (signature messageDigest pkSeed : List UInt8)
    (layer treeAddress keypairIndex : Nat) :
    forsPubkeyFromSigWith tweak signature messageDigest pkSeed layer treeAddress keypairIndex =
      forsPubkeyFromSig signature messageDigest pkSeed layer treeAddress keypairIndex := rfl

/-- A FORS node with `(nodeIndex + 1) * 2 ^ nodeHeight ≤ 2 ^ 32`, in a layer
below `2 ^ 8`, a tree address below `2 ^ 64` and a keypair index below
`2 ^ 32`, is the same under two tweaked-hash oracles that agree on in-range
addresses. -/
theorem forsNodeWith_congr {T T' : TweakOracle} (hT : TweakAgree T T') (skSeed : List UInt8)
    {nodeIndex nodeHeight : Nat} (pkSeed : List UInt8) {layer treeAddress keypairIndex : Nat}
    (hl : layer < 2 ^ 8) (ht : treeAddress < 2 ^ 64) (hk : keypairIndex < 2 ^ 32)
    (hi : (nodeIndex + 1) * 2 ^ nodeHeight ≤ 2 ^ 32) :
    forsNodeWith T skSeed nodeIndex nodeHeight pkSeed layer treeAddress keypairIndex =
      forsNodeWith T' skSeed nodeIndex nodeHeight pkSeed layer treeAddress keypairIndex := by
  induction nodeHeight generalizing nodeIndex with
  | zero =>
    simp only [pow_zero, mul_one] at hi
    simp only [forsNodeWith, forsSkGenWith]
    rw [hT _ _ _ (by simp only [Address.InRange]; omega),
      hT _ _ _ (by simp only [Address.InRange]; omega)]
  | succ c ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := node_bound_succ hi
    simp only [forsNodeWith, Nat.shiftLeft_eq, pow_one]
    rw [ih h₃, ih h₄, hT _ _ _ (by simp only [Address.InRange]; omega)]

/-- A FORS tree index `i * 2 ^ 13 + d`, for `i < 10` and `d < 2 ^ 13`, is below
`2 ^ 17`. -/
theorem forsTreeIndex_lt {i d : Nat} (hi : i < sphxForsCount) (hd : d < 2 ^ sphxForsHeight) :
    i * 2 ^ sphxForsHeight + d < 2 ^ 17 := by
  simp only [sphxForsCount, sphxForsHeight] at hi hd ⊢
  omega

/-- FORS signing, in a layer below `2 ^ 8`, a tree address below `2 ^ 64` and a
keypair index below `2 ^ 32`, gives the same signature under two tweaked-hash
oracles that agree on in-range addresses. -/
theorem forsSignWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (messageDigest skSeed pkSeed : List UInt8) {layer treeAddress keypairIndex : Nat}
    (hl : layer < 2 ^ 8) (ht : treeAddress < 2 ^ 64) (hk : keypairIndex < 2 ^ 32) :
    forsSignWith T messageDigest skSeed pkSeed layer treeAddress keypairIndex =
      forsSignWith T' messageDigest skSeed pkSeed layer treeAddress keypairIndex := by
  unfold forsSignWith
  dsimp only
  congr 1
  apply List.map_congr_left
  intro i hi
  have htree := forsTreeIndex_lt (List.mem_range.mp hi)
    (base2b_getD_lt messageDigest sphxForsHeight sphxForsCount i)
  generalize i * 2 ^ sphxForsHeight + (base2b messageDigest sphxForsHeight sphxForsCount).getD i 0
    = treeIndex at htree ⊢
  unfold forsSkGenWith
  rw [hT _ _ _ (by simp only [Address.InRange]; omega)]
  congr 2
  apply List.map_congr_left
  intro j hj
  have hj : j < 13 := List.mem_range.mp hj
  exact forsNodeWith_congr hT _ _ hl ht hk
    (le_trans (sibling_succ_mul_le (n := 17) htree (by omega))
      (Nat.pow_le_pow_right (by omega) (show 17 ≤ 32 by omega)))

/-- FORS public-key recovery, in a layer below `2 ^ 8`, a tree address below
`2 ^ 64` and a keypair index below `2 ^ 32`, gives the same key under two
tweaked-hash oracles that agree on in-range addresses. -/
theorem forsPubkeyFromSigWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (signature messageDigest pkSeed : List UInt8) {layer treeAddress keypairIndex : Nat}
    (hl : layer < 2 ^ 8) (ht : treeAddress < 2 ^ 64) (hk : keypairIndex < 2 ^ 32) :
    forsPubkeyFromSigWith T signature messageDigest pkSeed layer treeAddress keypairIndex =
      forsPubkeyFromSigWith T' signature messageDigest pkSeed layer treeAddress keypairIndex := by
  unfold forsPubkeyFromSigWith
  dsimp only
  rw [hT _ _ _ (by simp only [Address.InRange]; omega)]
  congr 2
  apply List.map_congr_left
  intro i hi
  have htree := forsTreeIndex_lt (List.mem_range.mp hi)
    (base2b_getD_lt messageDigest sphxForsHeight sphxForsCount i)
  generalize i * 2 ^ sphxForsHeight + (base2b messageDigest sphxForsHeight sphxForsCount).getD i 0
    = treeIndex at htree ⊢
  rw [hT _ _ _ (by simp only [Address.InRange]; omega)]
  refine merkleAuthRootWith_congr hT _ _ _ _ _ _ fun k hk' => ?_
  have := Nat.shiftRight_le treeIndex (k + 1)
  simp only [sphxForsHeight] at hk'
  simp only [Address.InRange]
  omega

/-! ## FXMSS -/

/-- `fxmssNode` with the tweaked hash `T` in place of `H` and the WOTS+C
hashes. -/
def fxmssNodeWith (T : TweakOracle) (skSeed : List UInt8) (nodeIndex nodeHeight : Nat)
    (pkSeed : List UInt8) (treeBalanced : Bool) (treeDepth : Nat) : List UInt8 :=
  match nodeHeight with
  | 0 => wotsCPubkeyGenWith T skSeed pkSeed 0 nodeIndex treeBalanced treeDepth
  | childHeight + 1 =>
    if fxmssHeight - (childHeight + 1) = treeDepth ∨ (!treeBalanced ∧ nodeIndex = 1) then
      wotsCPubkeyGenWith T skSeed pkSeed (childHeight + 1) nodeIndex treeBalanced treeDepth
    else
      let lchildIndex := nodeIndex <<< 1
      let lchild := fxmssNodeWith T skSeed lchildIndex childHeight pkSeed treeBalanced treeDepth
      let rchild :=
        fxmssNodeWith T skSeed (lchildIndex + 1) childHeight pkSeed treeBalanced treeDepth
      T pkSeed (.fxmssTree (childHeight + 1) nodeIndex) (lchild ++ rchild)

/-- `fxmssSign` with the tweaked hash `T` in place of the WOTS+C hashes and
`H`, and the grinding oracle `G` in place of `H_grind`. -/
def fxmssSignWith (T : TweakOracle) (G : GrindOracle) (messageDigest skSeed : List UInt8)
    (leafIndex leafHeight : Nat) (pkSeed : List UInt8) (treeBalanced : Bool) (treeDepth : Nat) :
    Except ShrincsError (List UInt8) := do
  let leafDepth := fxmssHeight - leafHeight
  let sig ← wotsCSignWith T G messageDigest skSeed pkSeed leafHeight leafIndex treeBalanced
    treeDepth
  return sig ++ concat ((List.range leafDepth).map fun level =>
    fxmssNodeWith T skSeed ((leafIndex >>> level) ^^^ 1) (leafHeight + level) pkSeed treeBalanced
      treeDepth)

/-- `fxmssPubkeyFromSig` with the tweaked hash `T` in place of the WOTS+C
hashes and `H`, and the grinding oracle `G` in place of `H_grind`. -/
def fxmssPubkeyFromSigWith (T : TweakOracle) (G : GrindOracle) (leafIndex leafHeight : Nat)
    (signature messageDigest pkSeed : List UInt8) : Option (List UInt8) :=
  let wotsSig := slice signature 0 (2 + wotsCChainsSize)
  let xmssAuth := slice signature (2 + wotsCChainsSize) signature.length
  let leafDepth := fxmssHeight - leafHeight
  match wotsCPubkeyFromSigWith T G wotsSig messageDigest pkSeed leafHeight leafIndex with
  | none => none
  | some node =>
    some (merkleAuthRootWith T pkSeed (fun h i => .fxmssTree (leafHeight + h) i) leafIndex
      xmssAuth node leafDepth)

/-- With `tweak` as the oracle, `fxmssNodeWith` is `fxmssNode`. -/
theorem fxmssNodeWith_tweak (skSeed : List UInt8) (nodeIndex nodeHeight : Nat)
    (pkSeed : List UInt8) (treeBalanced : Bool) (treeDepth : Nat) :
    fxmssNodeWith tweak skSeed nodeIndex nodeHeight pkSeed treeBalanced treeDepth =
      fxmssNode skSeed nodeIndex nodeHeight pkSeed treeBalanced treeDepth := by
  induction nodeHeight generalizing nodeIndex with
  | zero => rfl
  | succ c ih => simp only [fxmssNodeWith, fxmssNode, ih, wotsCPubkeyGenWith_tweak]; rfl

/-- With `tweak` and `hGrind` as the oracles, `fxmssSignWith` is `fxmssSign`. -/
theorem fxmssSignWith_tweak (messageDigest skSeed : List UInt8) (leafIndex leafHeight : Nat)
    (pkSeed : List UInt8) (treeBalanced : Bool) (treeDepth : Nat) :
    fxmssSignWith tweak hGrind messageDigest skSeed leafIndex leafHeight pkSeed treeBalanced
        treeDepth =
      fxmssSign messageDigest skSeed leafIndex leafHeight pkSeed treeBalanced treeDepth := by
  simp only [fxmssSignWith, fxmssSign, wotsCSignWith_tweak, fxmssNodeWith_tweak]

/-- With `tweak` and `hGrind` as the oracles, `fxmssPubkeyFromSigWith` is
`fxmssPubkeyFromSig`. -/
theorem fxmssPubkeyFromSigWith_tweak (leafIndex leafHeight : Nat)
    (signature messageDigest pkSeed : List UInt8) :
    fxmssPubkeyFromSigWith tweak hGrind leafIndex leafHeight signature messageDigest pkSeed =
      fxmssPubkeyFromSig leafIndex leafHeight signature messageDigest pkSeed := by
  unfold fxmssPubkeyFromSigWith fxmssPubkeyFromSig
  dsimp only
  rw [wotsCPubkeyFromSigWith_tweak]
  cases wotsCPubkeyFromSig (slice signature 0 (2 + wotsCChainsSize)) messageDigest pkSeed
    leafHeight leafIndex <;> rfl

/-- The bounds under which an FXMSS node `(nodeIndex, nodeHeight)` lies in the
tree: its height is at most 255 and its depth `255 - nodeHeight` at most the
tree depth, which is below `2 ^ 8`; in a balanced tree the depth is at most
`BXMSS_MAX_DEPTH` and the index below `2 ^ depth`; in an unbalanced tree the
index is 0 or 1. -/
def FxmssNodeBound (treeBalanced : Bool) (treeDepth nodeIndex nodeHeight : Nat) : Prop :=
  nodeHeight ≤ fxmssHeight ∧ fxmssHeight - nodeHeight ≤ treeDepth ∧ treeDepth < 2 ^ 8 ∧
    (treeBalanced = true →
      treeDepth ≤ bxmssMaxDepth ∧ nodeIndex < 2 ^ (fxmssHeight - nodeHeight)) ∧
    (treeBalanced = false → nodeIndex ≤ 1)

/-- A node within the FXMSS bounds has an index below `2 ^ 64`. -/
theorem FxmssNodeBound.index_lt {treeBalanced : Bool} {treeDepth nodeIndex nodeHeight : Nat}
    (h : FxmssNodeBound treeBalanced treeDepth nodeIndex nodeHeight) : nodeIndex < 2 ^ 64 := by
  obtain ⟨-, hd, -, hb, hu⟩ := h
  cases treeBalanced with
  | true =>
    obtain ⟨hmax, hi⟩ := hb rfl
    simp only [bxmssMaxDepth] at hmax
    exact lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega))
  | false => have := hu rfl; omega

/-- An FXMSS node within the FXMSS bounds is the same under two tweaked-hash
oracles that agree on in-range addresses. -/
theorem fxmssNodeWith_congr {T T' : TweakOracle} (hT : TweakAgree T T') (skSeed : List UInt8)
    {nodeIndex nodeHeight : Nat} (pkSeed : List UInt8) {treeBalanced : Bool} {treeDepth : Nat}
    (hb : FxmssNodeBound treeBalanced treeDepth nodeIndex nodeHeight) :
    fxmssNodeWith T skSeed nodeIndex nodeHeight pkSeed treeBalanced treeDepth =
      fxmssNodeWith T' skSeed nodeIndex nodeHeight pkSeed treeBalanced treeDepth := by
  induction nodeHeight generalizing nodeIndex with
  | zero => exact wotsCPubkeyGenWith_congr hT _ _ _ (by omega) hb.index_lt hb.2.2.1
  | succ c ih =>
    have hidx := hb.index_lt
    obtain ⟨hh, hd, hd8, hbal, hunbal⟩ := hb
    simp only [fxmssHeight] at hh hd hbal
    unfold fxmssNodeWith
    split
    · exact wotsCPubkeyGenWith_congr hT _ _ _ (by omega) hidx hd8
    · rename_i hleaf
      simp only [fxmssHeight, not_or] at hleaf
      obtain ⟨hdep, hone⟩ := hleaf
      have hchild : ∀ x, (treeBalanced = true → x < 2 * 2 ^ (255 - (c + 1))) →
          (treeBalanced = false → x ≤ 1) → FxmssNodeBound treeBalanced treeDepth x c := by
        intro x hx₁ hx₂
        refine ⟨by simp only [fxmssHeight]; omega, by simp only [fxmssHeight]; omega, hd8,
          fun hbt => ⟨(hbal hbt).1, ?_⟩, hx₂⟩
        simp only [fxmssHeight]
        rw [show 255 - c = (255 - (c + 1)) + 1 by omega, pow_succ]
        have := hx₁ hbt
        omega
      have hl := hchild (nodeIndex * 2) (fun hbt => by have := (hbal hbt).2; omega)
        (fun hbf => by
          have := hunbal hbf
          have : nodeIndex ≠ 1 := fun h => hone (by simp [hbf, h])
          omega)
      have hr := hchild (nodeIndex * 2 + 1) (fun hbt => by have := (hbal hbt).2; omega)
        (fun hbf => by
          have := hunbal hbf
          have : nodeIndex ≠ 1 := fun h => hone (by simp [hbf, h])
          omega)
      simp only [Nat.shiftLeft_eq, pow_one]
      rw [ih hl, ih hr, hT _ _ _ (by simp only [Address.InRange]; omega)]

/-- An index of at most 1, shifted right and with its low bit flipped, is
again at most 1. -/
theorem shiftRight_xor_one_le_one {x : Nat} (hx : x ≤ 1) (j : Nat) : (x >>> j) ^^^ 1 ≤ 1 := by
  have h := Nat.shiftRight_le x j
  generalize x >>> j = y at h ⊢
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> decide

/-- FXMSS signing at a leaf `(leafIndex, leafHeight)` within the FXMSS bounds
gives the same result under two tweaked-hash oracles and two grinding
oracles that agree on in-range addresses. -/
theorem fxmssSignWith_congr {T T' : TweakOracle} {G G' : GrindOracle} (hT : TweakAgree T T')
    (hG : GrindAgree G G') (messageDigest skSeed : List UInt8) {leafIndex leafHeight : Nat}
    (pkSeed : List UInt8) {treeBalanced : Bool} {treeDepth : Nat}
    (hb : FxmssNodeBound treeBalanced treeDepth leafIndex leafHeight) :
    fxmssSignWith T G messageDigest skSeed leafIndex leafHeight pkSeed treeBalanced treeDepth =
      fxmssSignWith T' G' messageDigest skSeed leafIndex leafHeight pkSeed treeBalanced
        treeDepth := by
  have hidx := hb.index_lt
  obtain ⟨hh, hd, hd8, hbal, hunbal⟩ := hb
  simp only [fxmssHeight] at hh hd hbal
  unfold fxmssSignWith
  dsimp only
  rw [wotsCSignWith_congr hT hG _ _ _ _ (by omega) hidx hd8]
  cases wotsCSignWith T' G' messageDigest skSeed pkSeed leafHeight leafIndex treeBalanced
    treeDepth with
  | error e => rfl
  | ok w =>
    simp only [bind, Except.bind, pure, Except.pure]
    refine congrArg (fun l => Except.ok (w ++ concat l)) ?_
    apply List.map_congr_left
    intro level hlevel
    have hlevel : level < 255 - leafHeight := List.mem_range.mp hlevel
    refine fxmssNodeWith_congr hT _ _ ⟨by simp only [fxmssHeight]; omega,
      by simp only [fxmssHeight]; omega, hd8, fun hbt => ⟨(hbal hbt).1, ?_⟩,
      fun hbf => shiftRight_xor_one_le_one (hunbal hbf) _⟩
    simp only [fxmssHeight]
    rw [show 255 - (leafHeight + level) = (255 - leafHeight) - level by omega]
    exact sibling_lt (hbal hbt).2 hlevel

/-- FXMSS root recovery at a leaf height of at most 255 and a leaf index below
`2 ^ 64` gives the same result under two tweaked-hash oracles and two
grinding oracles that agree on in-range addresses. -/
theorem fxmssPubkeyFromSigWith_congr {T T' : TweakOracle} {G G' : GrindOracle}
    (hT : TweakAgree T T') (hG : GrindAgree G G') {leafIndex leafHeight : Nat}
    (signature messageDigest pkSeed : List UInt8) (hh : leafHeight ≤ fxmssHeight)
    (hi : leafIndex < 2 ^ 64) :
    fxmssPubkeyFromSigWith T G leafIndex leafHeight signature messageDigest pkSeed =
      fxmssPubkeyFromSigWith T' G' leafIndex leafHeight signature messageDigest pkSeed := by
  simp only [fxmssHeight] at hh
  unfold fxmssPubkeyFromSigWith
  dsimp only
  rw [wotsCPubkeyFromSigWith_congr hT hG _ _ _ (by omega) hi]
  cases wotsCPubkeyFromSigWith T' G' (slice signature 0 (2 + wotsCChainsSize)) messageDigest
    pkSeed leafHeight leafIndex with
  | none => rfl
  | some node =>
    refine congrArg some (merkleAuthRootWith_congr hT _ _ _ _ _ _ fun k hk => ?_)
    have := Nat.shiftRight_le leafIndex (k + 1)
    simp only [fxmssHeight] at hk
    simp only [Address.InRange]
    omega

/-! ## The hypertree -/

/-- `hypertreeSignLoop` with the tweaked hash `T` in place of the XMSS
hashes. -/
def hypertreeSignLoopWith (T : TweakOracle) (skSeed pkSeed : List UInt8) (j : Nat) :
    (remaining : Nat) → (message : List UInt8) → (treeIndex leafIndex : Nat) → List UInt8
  | 0, _, _, _ => []
  | remaining + 1, message, treeIndex, leafIndex =>
    let layerSig := xmssSignWith T message skSeed leafIndex pkSeed j treeIndex
    let message := xmssPubkeyFromSigWith T leafIndex layerSig message pkSeed j treeIndex
    layerSig ++ hypertreeSignLoopWith T skSeed pkSeed (j + 1) remaining message
      (treeIndex >>> sphxXmssHeight) (treeIndex % 2 ^ sphxXmssHeight)

/-- `hypertreeSign` with the tweaked hash `T` in place of the XMSS hashes. -/
def hypertreeSignWith (T : TweakOracle) (message skSeed pkSeed : List UInt8)
    (treeIndex leafIndex : Nat) : List UInt8 :=
  hypertreeSignLoopWith T skSeed pkSeed 0 sphxLayerCount message treeIndex leafIndex

/-- `hypertreeVerifyLoop` with the tweaked hash `T` in place of the XMSS
hashes. -/
def hypertreeVerifyLoopWith (T : TweakOracle) (signature pkSeed : List UInt8) (j : Nat) :
    (remaining : Nat) → (message : List UInt8) → (treeIndex leafIndex : Nat) → List UInt8
  | 0, message, _, _ => message
  | remaining + 1, message, treeIndex, leafIndex =>
    let layerSig := slice signature (j * sphxXmssSignatureSize) ((j + 1) * sphxXmssSignatureSize)
    let message := xmssPubkeyFromSigWith T leafIndex layerSig message pkSeed j treeIndex
    hypertreeVerifyLoopWith T signature pkSeed (j + 1) remaining message
      (treeIndex >>> sphxXmssHeight) (treeIndex % 2 ^ sphxXmssHeight)

/-- `hypertreeVerify` with the tweaked hash `T` in place of the XMSS hashes. -/
def hypertreeVerifyWith (T : TweakOracle) (message signature pkSeed : List UInt8)
    (treeIndex leafIndex : Nat) (slRoot : List UInt8) : Bool :=
  hypertreeVerifyLoopWith T signature pkSeed 0 sphxLayerCount message treeIndex leafIndex ==
    slRoot

/-- With `tweak` as the oracle, `hypertreeSignLoopWith` is `hypertreeSignLoop`. -/
theorem hypertreeSignLoopWith_tweak (skSeed pkSeed : List UInt8) (j remaining : Nat)
    (message : List UInt8) (treeIndex leafIndex : Nat) :
    hypertreeSignLoopWith tweak skSeed pkSeed j remaining message treeIndex leafIndex =
      hypertreeSignLoop skSeed pkSeed j remaining message treeIndex leafIndex := by
  induction remaining generalizing j message treeIndex leafIndex with
  | zero => rfl
  | succ n ih =>
    simp only [hypertreeSignLoopWith, hypertreeSignLoop, ih, xmssSignWith_tweak,
      xmssPubkeyFromSigWith_tweak]

/-- With `tweak` as the oracle, `hypertreeSignWith` is `hypertreeSign`. -/
theorem hypertreeSignWith_tweak (message skSeed pkSeed : List UInt8) (treeIndex leafIndex : Nat) :
    hypertreeSignWith tweak message skSeed pkSeed treeIndex leafIndex =
      hypertreeSign message skSeed pkSeed treeIndex leafIndex :=
  hypertreeSignLoopWith_tweak ..

/-- With `tweak` as the oracle, `hypertreeVerifyLoopWith` is
`hypertreeVerifyLoop`. -/
theorem hypertreeVerifyLoopWith_tweak (signature pkSeed : List UInt8) (j remaining : Nat)
    (message : List UInt8) (treeIndex leafIndex : Nat) :
    hypertreeVerifyLoopWith tweak signature pkSeed j remaining message treeIndex leafIndex =
      hypertreeVerifyLoop signature pkSeed j remaining message treeIndex leafIndex := by
  induction remaining generalizing j message treeIndex leafIndex with
  | zero => rfl
  | succ n ih =>
    simp only [hypertreeVerifyLoopWith, hypertreeVerifyLoop, ih, xmssPubkeyFromSigWith_tweak]

/-- With `tweak` as the oracle, `hypertreeVerifyWith` is `hypertreeVerify`. -/
theorem hypertreeVerifyWith_tweak (message signature pkSeed : List UInt8)
    (treeIndex leafIndex : Nat) (slRoot : List UInt8) :
    hypertreeVerifyWith tweak message signature pkSeed treeIndex leafIndex slRoot =
      hypertreeVerify message signature pkSeed treeIndex leafIndex slRoot := by
  simp only [hypertreeVerifyWith, hypertreeVerify, hypertreeVerifyLoopWith_tweak]

/-- The hypertree signing loop from layer `j` with `remaining` layers left,
`j + remaining ≤ 2 ^ 8`, a tree index below `2 ^ 64` and a leaf index below
`2 ^ 9`, gives the same result under two tweaked-hash oracles that agree on
in-range addresses. -/
theorem hypertreeSignLoopWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (skSeed pkSeed : List UInt8) (remaining : Nat) :
    ∀ (j : Nat) (message : List UInt8) (treeIndex leafIndex : Nat), j + remaining ≤ 2 ^ 8 →
      treeIndex < 2 ^ 64 → leafIndex < 2 ^ sphxXmssHeight →
      hypertreeSignLoopWith T skSeed pkSeed j remaining message treeIndex leafIndex =
        hypertreeSignLoopWith T' skSeed pkSeed j remaining message treeIndex leafIndex := by
  induction remaining with
  | zero => intros; rfl
  | succ n ih =>
    intro j message treeIndex leafIndex hj ht hl
    have hl32 : leafIndex < 2 ^ 32 := by simp only [sphxXmssHeight] at hl; omega
    simp only [hypertreeSignLoopWith]
    rw [xmssSignWith_congr hT _ _ _ (by omega) ht hl,
      xmssPubkeyFromSigWith_congr hT _ _ _ (by omega) ht hl32,
      ih _ _ _ _ (by omega) (lt_of_le_of_lt (Nat.shiftRight_le _ _) ht)
        (Nat.mod_lt _ (Nat.two_pow_pos _))]

/-- Hypertree signing with a tree index below `2 ^ 64` and a leaf index below
`2 ^ 9` gives the same signature under two tweaked-hash oracles that agree on
in-range addresses. -/
theorem hypertreeSignWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (message skSeed pkSeed : List UInt8) {treeIndex leafIndex : Nat} (ht : treeIndex < 2 ^ 64)
    (hl : leafIndex < 2 ^ sphxXmssHeight) :
    hypertreeSignWith T message skSeed pkSeed treeIndex leafIndex =
      hypertreeSignWith T' message skSeed pkSeed treeIndex leafIndex :=
  hypertreeSignLoopWith_congr hT _ _ _ _ _ _ _ (by simp [sphxLayerCount]) ht hl

/-- The hypertree verifying loop from layer `j` with `remaining` layers left,
`j + remaining ≤ 2 ^ 8`, a tree index below `2 ^ 64` and a leaf index below
`2 ^ 32`, gives the same root under two tweaked-hash oracles that agree on
in-range addresses. -/
theorem hypertreeVerifyLoopWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (signature pkSeed : List UInt8) (remaining : Nat) :
    ∀ (j : Nat) (message : List UInt8) (treeIndex leafIndex : Nat), j + remaining ≤ 2 ^ 8 →
      treeIndex < 2 ^ 64 → leafIndex < 2 ^ 32 →
      hypertreeVerifyLoopWith T signature pkSeed j remaining message treeIndex leafIndex =
        hypertreeVerifyLoopWith T' signature pkSeed j remaining message treeIndex leafIndex := by
  induction remaining with
  | zero => intros; rfl
  | succ n ih =>
    intro j message treeIndex leafIndex hj ht hl
    simp only [hypertreeVerifyLoopWith]
    rw [xmssPubkeyFromSigWith_congr hT _ _ _ (by omega) ht hl,
      ih _ _ _ _ (by omega) (lt_of_le_of_lt (Nat.shiftRight_le _ _) ht)
        (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
          (by simp only [sphxXmssHeight]; omega))]

/-- Hypertree verification with a tree index below `2 ^ 64` and a leaf index
below `2 ^ 32` gives the same answer under two tweaked-hash oracles that
agree on in-range addresses. -/
theorem hypertreeVerifyWith_congr {T T' : TweakOracle} (hT : TweakAgree T T')
    (message signature pkSeed : List UInt8) {treeIndex leafIndex : Nat}
    (ht : treeIndex < 2 ^ 64) (hl : leafIndex < 2 ^ 32) (slRoot : List UInt8) :
    hypertreeVerifyWith T message signature pkSeed treeIndex leafIndex slRoot =
      hypertreeVerifyWith T' message signature pkSeed treeIndex leafIndex slRoot := by
  unfold hypertreeVerifyWith
  rw [hypertreeVerifyLoopWith_congr hT _ _ _ _ _ _ _ (by simp [sphxLayerCount]) ht hl]

end BtcLean.Shrincs
