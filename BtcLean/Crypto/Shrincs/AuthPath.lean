import BtcLean.Crypto.Shrincs.Hash
import Mathlib.Data.Nat.Bitwise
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

  The reference writes this loop out three times; the transcription writes
  it once, as `chainSteps` does for the two WOTS chain loops. The FXMSS
  loop tests `ancestor_index % 2 == 0` with the branches swapped and builds
  the parent index as `ancestor_index >> 1`, where
  `ancestor_index = leaf_index >> level`; both are the same tests and values
  as here. The FORS loop slices siblings from the whole signature at
  `signature_offset + 16 * (j + 1)`; its caller passes the tree's sibling
  block as `auth`, and a slice of that block is the same bytes.

  Checked claims:
  - `merkleAuthRoot_concat`: for any tree of 16-byte nodes in which each
    ancestor of the leaf is `H` of its two children, climbing the path of the
    leaf's siblings reaches the leaf's ancestor at the top.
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

/-- Climbing an authentication path built from a tree's siblings, starting from
the leaf at `leafIndex`, reaches that leaf's ancestor `levels` levels up, for
any tree whose 16-byte nodes along the path are `H` of their children. -/
theorem merkleAuthRoot_concat (pkSeed : List UInt8) (parent : Nat → Nat → Address)
    (node : Nat → Nat → List UInt8) (leafIndex levels : Nat)
    (hlen : ∀ k j, (node k j).length = 16)
    (hnode : ∀ k < levels, node (k + 1) (leafIndex >>> (k + 1)) =
      hashH pkSeed (parent (k + 1) (leafIndex >>> (k + 1)))
        (node k (2 * (leafIndex >>> (k + 1))) ++ node k (2 * (leafIndex >>> (k + 1)) + 1))) :
    merkleAuthRoot pkSeed parent leafIndex
        (concat ((List.range levels).map fun j => node j ((leafIndex >>> j) ^^^ 1)))
        (node 0 leafIndex) levels = node levels (leafIndex >>> levels) := by
  have hauth : ∀ y ∈ (List.range levels).map (fun j => node j ((leafIndex >>> j) ^^^ 1)),
      y.length = 16 := by
    simp only [List.mem_map]
    rintro _ ⟨j, -, rfl⟩
    exact hlen _ _
  suffices h : ∀ n ≤ levels, (List.range n).foldl (fun node' k =>
      let adrs := parent (k + 1) (leafIndex >>> (k + 1))
      let sibling := slice (concat ((List.range levels).map fun j =>
        node j ((leafIndex >>> j) ^^^ 1))) (k * 16) ((k + 1) * 16)
      if (leafIndex >>> k) % 2 = 1 then hashH pkSeed adrs (sibling ++ node')
      else hashH pkSeed adrs (node' ++ sibling)) (node 0 leafIndex) =
        node n (leafIndex >>> n) from h levels le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [slice_concat hauth (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    have hsucc : leafIndex >>> (n + 1) = (leafIndex >>> n) / 2 := Nat.shiftRight_succ _ _
    rw [hnode n (by omega)]
    split
    · rename_i hodd
      rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr hodd),
        show leafIndex >>> n - 1 = 2 * (leafIndex >>> (n + 1)) by omega,
        show leafIndex >>> n = 2 * (leafIndex >>> (n + 1)) + 1 by omega]
    · rename_i heven
      rw [Nat.xor_one_of_even (Nat.even_iff.mpr (by omega)),
        show leafIndex >>> n + 1 = 2 * (leafIndex >>> (n + 1)) + 1 by omega,
        show leafIndex >>> n = 2 * (leafIndex >>> (n + 1)) by omega]

end BtcLean.Shrincs
