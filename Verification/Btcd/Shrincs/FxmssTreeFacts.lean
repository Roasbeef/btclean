import BtcLean.Crypto.Shrincs.Fxmss

/-!
  # Translating FXMSS depth into height

  Go descends from a root at depth zero. The specification recurses on
  the remaining height, starting at 255.

  Checked claims:
  * `fxmss_leaf` computes the public key at a leaf.
  * `fxmss_parent` expresses an internal node in terms of the next depth.
-/

namespace Perennial.ShrincsGo

/-- The last level of either tree and each right child of an unbalanced
tree are WOTS+C public keys. -/
theorem fxmss_leaf (sk pkSeed : List UInt8) (i d : Nat) (balanced : Bool) (D : Nat)
    (hleaf : d = D ∨ !balanced ∧ i = 1) (hd : d ≤ 255) :
    BtcLean.Shrincs.fxmssNode sk i (255 - d) pkSeed balanced D =
      BtcLean.Shrincs.wotsCPubkeyGen sk pkSeed (255 - d) i balanced D := by
  cases h : 255 - d with
  | zero => rfl
  | succ j =>
    have hd' : BtcLean.Shrincs.fxmssHeight - (j + 1) = d := by
      change 255 - (j + 1) = _; omega
    simp only [BtcLean.Shrincs.fxmssNode, hd', hleaf, ↓reduceIte]

/-- A prescribed internal node hashes its two children, left child first. -/
theorem fxmss_parent (sk pkSeed : List UInt8) (i d : Nat) (balanced : Bool) (D : Nat)
    (hnode : balanced = true ∨ i ≠ 1) (hd : d < D) (hD : D ≤ 255) :
    BtcLean.Shrincs.fxmssNode sk i (255 - d) pkSeed balanced D =
      BtcLean.Shrincs.hashH pkSeed (.fxmssTree (255 - d) i)
        (BtcLean.Shrincs.fxmssNode sk (2 * i) (255 - (d + 1)) pkSeed balanced D ++
         BtcLean.Shrincs.fxmssNode sk (2 * i + 1) (255 - (d + 1)) pkSeed balanced D) := by
  have ha : 255 - d = 255 - (d + 1) + 1 := by omega
  have hb : ¬ (BtcLean.Shrincs.fxmssHeight - (255 - (d + 1) + 1) = D ∨
      (!balanced ∧ i = 1)) := by
    rintro (h | ⟨h, rfl⟩)
    · change 255 - (255 - (d + 1) + 1) = D at h; omega
    · simp [hnode.resolve_right (by simp)] at h
  rw [ha]
  simp only [BtcLean.Shrincs.fxmssNode, hb, ↓reduceIte, Nat.shiftLeft_eq, pow_one, Nat.mul_comm]

end Perennial.ShrincsGo
