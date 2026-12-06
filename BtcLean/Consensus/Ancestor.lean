import BtcLean.Consensus.Header.MedianTimePast
/-!
  # Ancestors by height

  Bitcoin Core v28.0 reads earlier blocks through
  `CBlockIndex::GetAncestor(height)` (`src/chain.h:324-325`), which returns
  the entry at that height on the branch of the entry it is called on. BIP68
  calls it on the block being connected to find the median time past of the
  block before a spent coin's block (`src/consensus/tx_verify.cpp:74`).

  Here a block at height `height` is given with its previous headers as a
  tip-first list, as in `HeaderContext`: the parent first, genesis last. The
  height convention is that genesis has height `0`, so for a list that
  starts at genesis the list has `height` elements and its element at index
  `i` is the header at height `height - 1 - i`. `ancestorHeaders height
  previous a` is the suffix of the list whose head is the header at height
  `a`: the ancestor and its own ancestors, tip-first, which is the list
  `medianTimePast` reads for that ancestor.

  The lookup is defined by dropping `height - 1 - a` headers, so it is total.
  For `a` at least `height` (the new block itself or a later height, which
  Core never asks for here, since a spent coin is never created above the
  block that spends it) it returns the whole list. Nothing checks that the
  list has `height` elements; `ancestorHeaders_length` states what the
  convention gives.

  Checked claims:

  * `ancestorHeaders_parent`: the ancestor at `height - 1` is the parent,
    so its list is the whole list of previous headers.
  * `head?_ancestorHeaders`: for a block whose height is the number of its
    previous headers, the head of the list for an ancestor below it is the
    header at that index from the genesis end.
  * `ancestorHeaders_length`: under the height convention the list for an
    ancestor at height `a` below `height` has `a + 1` headers, so its head
    is the header at height `a`.
  * `ancestorHeaders_append`, `ancestorMedianTimePast_append`: putting more
    headers on top of the list, and raising the height by their number,
    does not change the ancestor list or its median time past at any height
    below the old height.
-/

namespace BtcLean.Consensus

/-- The headers from the ancestor at height `ancestorHeight` down to the
bottom of `previous`, tip-first, for a block at height `height` whose
previous headers are `previous`: `previous` with its first
`height - 1 - ancestorHeight` headers removed. -/
def ancestorHeaders (height : Nat) (previous : List BlockHeader) (ancestorHeight : Nat) :
    List BlockHeader :=
  previous.drop (height - 1 - ancestorHeight)

/-- The median time past of the ancestor at height `ancestorHeight`,
`GetAncestor(ancestorHeight)->GetMedianTimePast()`, for a block at height
`height` whose previous headers are `previous`. -/
def ancestorMedianTimePast (height : Nat) (previous : List BlockHeader)
    (ancestorHeight : Nat) : Nat :=
  medianTimePast (ancestorHeaders height previous ancestorHeight)

/-- The ancestor at height `height - 1` is the parent: its list is the
whole list of previous headers. -/
theorem ancestorHeaders_parent (height : Nat) (previous : List BlockHeader) :
    ancestorHeaders height previous (height - 1) = previous := by
  simp [ancestorHeaders]

/-- For a block whose height is the number of its previous headers, the head
of the list for an ancestor at a height `a` below it is the header at index
`a` from the genesis end, the header Core's `GetAncestor(a)` returns. -/
theorem head?_ancestorHeaders {previous : List BlockHeader} {a : Nat}
    (hlt : a < previous.length) :
    (ancestorHeaders previous.length previous a).head? = previous.reverse[a]? := by
  rw [ancestorHeaders, List.head?_drop, List.getElem?_reverse hlt]

/-- If the previous headers number `height`, the list for an ancestor at a
height `a` below `height` has `a + 1` headers. -/
theorem ancestorHeaders_length {height a : Nat} {previous : List BlockHeader}
    (hlength : previous.length = height) (hlt : a < height) :
    (ancestorHeaders height previous a).length = a + 1 := by
  simp only [ancestorHeaders, List.length_drop, hlength]
  omega

/-- Putting the headers `newer` on top of `previous` and raising the height
by their number leaves the list for an ancestor at a height below the old
height unchanged. -/
theorem ancestorHeaders_append {height a : Nat} (newer previous : List BlockHeader)
    (hlt : a < height) :
    ancestorHeaders (height + newer.length) (newer ++ previous) a =
      ancestorHeaders height previous a := by
  unfold ancestorHeaders
  rw [show height + newer.length - 1 - a = newer.length + (height - 1 - a) by omega,
    List.drop_append]
  simp

/-- Putting the headers `newer` on top of `previous` and raising the height
by their number leaves the median time past of an ancestor at a height
below the old height unchanged. -/
theorem ancestorMedianTimePast_append {height a : Nat} (newer previous : List BlockHeader)
    (hlt : a < height) :
    ancestorMedianTimePast (height + newer.length) (newer ++ previous) a =
      ancestorMedianTimePast height previous a := by
  unfold ancestorMedianTimePast
  rw [ancestorHeaders_append newer previous hlt]

end BtcLean.Consensus
