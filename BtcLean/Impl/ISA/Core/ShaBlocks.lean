import BtcLean.Crypto.Sha256

/-!
  # Splitting SHA-256 at whole blocks

  Core's Write method compresses full blocks. Finalize resumes
  from that state with the buffered bytes and the padding. The
  two folds here use the existing word packing and compression.

  Checked claims:
  * Folding all padded blocks gives the specification's final state.
  * A block-aligned split preserves that fold and its eight words.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Sha256

/-- The compression loop uses these sixteen consecutive message words. -/
def block (words : Array UInt32) (b : Nat) : Array UInt32 :=
  (List.range 16).foldl (fun v j => v.setIfInBounds j words[16 * b + j]!)
    (Array.replicate 16 0)

/-- Process each complete 64-byte block, leaving any partial block for later. -/
def rounds (state : Array UInt32) (bytes : List UInt8) : Array UInt32 :=
  let words := toWords bytes.toArray
  (List.range (bytes.length / 64)).foldl (fun s i => compress s (block words i)) state

private theorem sizeWords (bytes : List UInt8) :
    (toWords bytes.toArray).size = bytes.length / 4 := by
  simp [toWords]

/-- The specification folds the padded message from its standard IV. -/
theorem rounds_pad (bytes : List UInt8) :
    rounds initialHash (pad bytes) = sha256State bytes := by
  simp [rounds, block, sha256State, sizeWords, Nat.div_div_eq_div_mul, List.range_eq_range']

private theorem sizeCompress (s b : Array UInt32) : (compress s b).size = 8 := by
  rfl

/-- Processing a whole number of blocks preserves the eight-word state size. -/
theorem sizeRounds {state : Array UInt32} (size : state.size = 8) (bytes : List UInt8) :
    (rounds state bytes).size = 8 := by
  unfold rounds
  generalize (List.range (bytes.length / 64)) = indices
  induction indices generalizing state with
  | nil => exact size
  | cons i is ih => exact ih (sizeCompress _ _)

private theorem atWord (bytes : List UInt8) (i : Nat) (hi : i < bytes.length / 4) :
    (toWords bytes.toArray)[i]! =
      beWord bytes[4 * i] bytes[4 * i + 1] bytes[4 * i + 2] bytes[4 * i + 3] := by
  rw [getElem!_pos _ _ (by rw [sizeWords]; exact hi)]
  simp (disch := omega) [toWords]

private theorem sameFold {α : Type} {f g : α → Nat → α} {xs : List Nat}
    (same : ∀ i ∈ xs, ∀ s, f s i = g s i) (init : α) :
    xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldl_cons, same i (by simp)]
    exact ih (fun j hj => same j (by simp [hj])) _

private theorem left (a b : List UInt8) (i : Nat) (hi : i < a.length / 64) :
    block (toWords (a ++ b).toArray) i = block (toWords a.toArray) i := by
  apply sameFold
  intro j hj s
  have lt := List.mem_range.mp hj
  rw [atWord _ _ (by rw [List.length_append]; omega), atWord _ _ (by omega)]
  simp (disch := omega) [List.getElem_append_left]

private theorem right (a b : List UInt8) (full : a.length % 64 = 0)
    (i : Nat) (hi : i < b.length / 64) :
    block (toWords (a ++ b).toArray) (a.length / 64 + i) = block (toWords b.toArray) i := by
  apply sameFold
  intro j hj s
  have lt := List.mem_range.mp hj
  rw [atWord _ _ (by rw [List.length_append]; omega), atWord _ _ (by omega)]
  have offset : 4 * (16 * (a.length / 64 + i) + j) = a.length + 4 * (16 * i + j) := by omega
  simp (disch := omega) [offset, Nat.add_assoc, List.getElem_append_right]

/-- A split on a block boundary preserves the order of all compression calls. -/
theorem rounds_append (state : Array UInt32) (a b : List UInt8) (full : a.length % 64 = 0) :
    rounds state (a ++ b) = rounds (rounds state a) b := by
  simp only [rounds, List.length_append, show (a.length + b.length) / 64 =
      a.length / 64 + b.length / 64 by omega, List.range_add, List.foldl_append, List.foldl_map]
  have first := sameFold (xs := List.range (a.length / 64))
    (f := fun s i => compress s (block (toWords (a ++ b).toArray) i))
    (g := fun s i => compress s (block (toWords a.toArray) i))
    (fun i hi s => congrArg (compress s) (left a b i (List.mem_range.mp hi))) state
  rw [first]
  apply sameFold
  exact fun i hi s => congrArg (compress s) (right a b full i (List.mem_range.mp hi))

end BtcLean.Impl.ISA.Core.Sha
