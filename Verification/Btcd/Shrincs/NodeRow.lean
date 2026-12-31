import Shrincs.Code

/-!
  # Rows of sixteen-byte tree nodes

  The FXMSS and XMSS folds use the same representation of a row. Go
  numbers the nodes from zero within the slice, even when the row starts
  at a nonzero index in the underlying tree.

  Checked claims:
  * `nodeRowLookup` reads the specified node at any index below the row length.
-/

namespace Perennial.ShrincsGo
open TxscriptCrypto (ofU8)
open github_com.btcsuite.btcd.shrincs
variable [GooseExts]

/-- A row holds the first `m` nodes of `f` as Go arrays. -/
def nodeRow (m : Nat) (f : Nat → List UInt8) : List node :=
  (List.range m).map fun i => array.mk 16 (ofU8 (f i))

/-- Reading position `i` below `m` returns the bytes of `f i`. -/
theorem nodeRowLookup (m : Nat) (f : Nat → List UInt8) (i : Nat) (hi : i < m) :
    (nodeRow m f)[i]? = some (array.mk 16 (ofU8 (f i))) := by
  simp [nodeRow, hi]


omit [GooseExts] in
/-- Replacing a value by the value read at the same position preserves a list. -/
theorem set_of_lookup {α : Type*} {xs : List α} {i : Nat} {x : α} (h : xs[i]? = some x) :
    xs.set i x = xs := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hi

end Perennial.ShrincsGo
