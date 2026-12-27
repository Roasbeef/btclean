import BtcLean.Impl.BitcoinCore.Merkle

/-!
  # The rolling merkle root of btcd

  btcd does not store a level of the merkle tree. It keeps the roots of the full
  trees over the transactions so far. A transaction joins the trees like a carry
  in a binary addition. At the end, btcd adds the last root again until one root
  is left.

  Checked claims:
  * `carry_length`: a hash joins two roots.
  * `carry_forest`: one more transaction gives the roots of the longer list.
  * `Level.start`, `Level.half`, `Level.again` and `Level.root`: the end of the
    computation keeps the merkle root, and the last root is the merkle root.
  * `forest_size`: there are at most as many roots as binary digits.
-/

namespace BtcLean.Impl.ISA.BlockRules

open Merkle BitcoinCore

/-- Add one node to the roots of the full trees. The last root comes first. The
number of nodes so far is `n`. -/
def carry (n : Nat) (roots : List Hash256) (x : Hash256) : List Hash256 :=
  match roots with
  | [] => [x]
  | r :: rest => if n % 2 = 1 then carry (n / 2) rest (combine r x) else x :: r :: rest

/-- The number of hashes that `carry` computes. -/
def joins (n : Nat) (roots : List Hash256) : Nat :=
  match roots with
  | [] => 0
  | _ :: rest => if n % 2 = 1 then joins (n / 2) rest + 1 else 0

/-- Each hash joins two roots. -/
theorem carry_length (n : Nat) (roots : List Hash256) (x : Hash256) :
    (carry n roots x).length + joins n roots = roots.length + 1 := by
  induction roots generalizing n x with
  | nil => rfl
  | cons r rest ih =>
    rw [carry, joins]
    split_ifs
    · have := ih (n / 2) (combine r x)
      simp only [List.length_cons]
      omega
    · simp

/-- The roots of the full trees over a list, with the last one first. -/
def forest (xs : List Hash256) : List Hash256 :=
  match xs with
  | [] => []
  | x :: rest =>
    if _odd : (x :: rest).length % 2 = 1 then
      (x :: rest).getLast (by simp) :: forest (foldLevel (x :: rest).dropLast)
    else forest (foldLevel (x :: rest))
  termination_by xs.length
  decreasing_by
    all_goals simp only [foldLevel_length, List.length_cons, List.length_dropLast] at *
    all_goals omega

/-- The last of an odd number of nodes is a root. -/
theorem forest_odd {xs : List Hash256} {x : Hash256} (even : xs.length % 2 = 0) :
    forest (xs ++ [x]) = x :: forest (foldLevel xs) := by
  rcases h : xs ++ [x] with _ | ⟨y, rest⟩
  · simp at h
  have len : (y :: rest).length = xs.length + 1 := by rw [← h]; simp
  rw [forest, dite_eq_left (by omega)]
  simp only [← h, List.dropLast_concat, List.getLast_concat]

/-- An even number of nodes has the roots of the next level. -/
theorem forest_even {xs : List Hash256} (even : xs.length % 2 = 0) :
    forest xs = forest (foldLevel xs) := by
  rcases xs with _ | ⟨y, rest⟩
  · rfl
  · rw [forest, dite_eq_right (by omega)]

/-- An even number of nodes and one more node on the next level. -/
theorem foldLevel_pair {xs : List Hash256} {x y : Hash256} (even : xs.length % 2 = 0) :
    foldLevel (xs ++ [x, y]) = foldLevel xs ++ [combine x y] := by
  rw [foldLevel_append _ _ even]
  rfl

/-- Adding a node to the roots gives the roots of the longer list. -/
theorem carry_forest (n : Nat) (xs : List Hash256) (x : Hash256) (len : xs.length = n) :
    carry n (forest xs) x = forest (xs ++ [x]) := by
  induction n using Nat.strong_induction_on generalizing xs x with
  | _ n ih =>
    by_cases odd : n % 2 = 1
    · obtain ⟨ys, y, rfl⟩ := (List.eq_nil_or_concat xs).resolve_left
        (by rintro rfl; simp at len; omega)
      rw [List.concat_eq_append] at *
      rw [List.length_append, List.length_singleton] at len
      rw [forest_odd (by omega), carry, ite_eq_left odd, ih (n / 2) (by omega), List.append_assoc]
      · rw [forest_even (xs := ys ++ ([y] ++ [x])) (by simp; omega)]
        exact (congrArg forest (foldLevel_pair (by omega))).symm
      · rw [foldLevel_length]; omega
    · rw [forest_odd (by omega), ← forest_even (by omega)]
      cases forest xs with
      | nil => rfl
      | cons r rest => rw [carry, ite_eq_right odd]

/-- Only the empty list has no roots. -/
theorem forest_nil {xs : List Hash256} (none : forest xs = []) : xs = [] := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
    · rfl
    rw [List.concat_eq_append] at *
    rw [List.length_append, List.length_singleton] at h
    by_cases odd : n % 2 = 1
    · rw [forest_odd (by omega)] at none
      cases none
    · rw [forest_even (by simp; omega)] at none
      have := congrArg List.length (ih _ (by rw [foldLevel_length]; simp; omega) none rfl)
      rw [foldLevel_length] at this
      simp at this
      omega

/-- These are the roots of the full trees over some list of `n` nodes. -/
def Filled (n : Nat) (roots : List Hash256) : Prop :=
  ∃ xs : List Hash256, xs.length = n ∧ forest xs = roots

/-- The last of an odd number of nodes is the last root. The others are the roots
of half as many nodes on the next level. -/
theorem Filled.odd {n : Nat} {roots : List Hash256} (h : Filled n roots) (odd : n % 2 = 1) :
    ∃ r rest, roots = r :: rest ∧ Filled (n / 2) rest := by
  obtain ⟨xs, len, rfl⟩ := h
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
  · simp at len; omega
  rw [List.concat_eq_append] at *
  rw [List.length_append, List.length_singleton] at len
  exact ⟨y, _, forest_odd (by omega), foldLevel ys, by rw [foldLevel_length]; omega, rfl⟩

/-- One level of the fold keeps the root. -/
theorem computeRoot_level {xs : List Hash256} (two : 2 ≤ xs.length) :
    computeRoot (foldLevel xs) = computeRoot xs := by
  match xs, two with
  | x :: y :: rest, _ => rw [computeRoot]

/-- An odd number of nodes has the same root with the last node twice. -/
theorem computeRoot_again {ys : List Hash256} {y : Hash256} (even : ys.length % 2 = 0)
    (some : ys ≠ []) : computeRoot (ys ++ [y] ++ [y]) = computeRoot (ys ++ [y]) := by
  have := List.length_pos_iff.mpr some
  rw [← computeRoot_level (by simp), ← computeRoot_level (xs := ys ++ [y]) (by simpa),
    List.append_assoc, foldLevel_append _ _ even, foldLevel_append _ _ even]
  rfl

/-- The nodes of some level of the tree with the root `h`. There are `n` of
them, and `roots` are the roots of their full trees. -/
def Level (n : Nat) (roots : List Hash256) (h : Hash256) : Prop :=
  ∃ ys : List Hash256, ys ≠ [] ∧ ys.length = n ∧ forest ys = roots ∧ computeRoot ys = h

variable {n : Nat} {roots : List Hash256} {h r : Hash256}

/-- An even number of nodes stands for half as many on the next level. -/
theorem Level.half (l : Level n roots h) (even : n % 2 = 0) : Level (n / 2) roots h := by
  obtain ⟨ys, some, len, eq, root⟩ := l
  have := List.length_pos_iff.mpr some
  refine ⟨foldLevel ys, fun none => ?_, ?_, ?_, ?_⟩
  · have := congrArg List.length none
    rw [foldLevel_length, List.length_nil] at this
    omega
  · rw [foldLevel_length]; omega
  · rw [← forest_even (by omega), eq]
  · rw [computeRoot_level (by omega), root]

/-- With an odd number of nodes, the last root is the last node. The tree has the
same root when it comes twice. -/
theorem Level.again (l : Level n (r :: roots) h) (odd : n % 2 = 1) (some : roots ≠ []) :
    Level (n + 1) (carry n (r :: roots) r) h := by
  obtain ⟨xs, -, len, eq, root⟩ := l
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
  · simp at len; omega
  rw [List.concat_eq_append] at *
  have len' : ys.length + 1 = n := by simpa using len
  obtain ⟨rfl, rest⟩ := List.cons.inj ((forest_odd (by omega)).symm.trans eq)
  refine ⟨ys ++ [y] ++ [y], by simp, by simp [len'], ?_, ?_⟩
  · rw [← carry_forest n _ y len, eq]
  · rw [computeRoot_again (by omega) ?_, root]
    rintro rfl
    exact some (by rw [← rest]; simp [forest, foldLevel])

/-- A single root is the root of the tree. -/
theorem Level.root (l : Level n [r] h) : r = h := by
  obtain ⟨xs, some, len, eq, root⟩ := l
  induction n using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
    · exact absurd rfl some
    rw [List.concat_eq_append] at *
    have len' : ys.length + 1 = n := by simpa using len
    by_cases odd : n % 2 = 1
    · obtain ⟨rfl, none⟩ := List.cons.inj ((forest_odd (by omega)).symm.trans eq)
      have := congrArg List.length (forest_nil none)
      rw [foldLevel_length, List.length_nil] at this
      obtain rfl := List.length_eq_zero_iff.mp (by omega : ys.length = 0)
      simpa [computeRoot] using root
    · refine ih (n / 2) (by omega) (foldLevel (ys ++ [y])) (fun none => ?_) ?_ ?_ ?_
      · have := congrArg List.length none
        rw [foldLevel_length, List.length_nil] at this
        omega
      · rw [foldLevel_length]; omega
      · rw [← forest_even (by omega), eq]
      · rw [computeRoot_level (by omega), root]

/-- All nodes have been added. -/
theorem Level.start {xs : List Hash256} (some : xs ≠ []) :
    Level xs.length (forest xs) (Merkle.root xs) :=
  ⟨xs, some, rfl, rfl, computeRoot_eq_root xs⟩

/-- There is a root. -/
theorem Level.some (l : Level n roots h) : roots ≠ [] := by
  rintro rfl
  obtain ⟨xs, some, -, eq, -⟩ := l
  exact some (forest_nil eq)

/-- One node has one root. -/
theorem Level.one (l : Level 1 roots h) : roots = [h] := by
  obtain ⟨xs, -, len, rfl, rfl⟩ := l
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
  simp [forest, foldLevel, computeRoot]

/-- The number of roots is at most the number of binary digits. -/
theorem forest_size (k : Nat) {xs : List Hash256} (lt : xs.length < 2 ^ k) :
    (forest xs).length ≤ k := by
  induction k generalizing xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (by simpa using lt : xs.length = 0)
    simp [forest]
  | succ k ih =>
    rw [Nat.pow_succ] at lt
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
    · simp [forest]
    rw [List.concat_eq_append] at *
    have len : (ys ++ [y]).length = ys.length + 1 := by simp
    by_cases odd : ys.length % 2 = 0
    · have := ih (xs := foldLevel ys) (by rw [foldLevel_length]; omega)
      rw [forest_odd odd, List.length_cons]
      omega
    · have := ih (xs := foldLevel (ys ++ [y])) (by rw [foldLevel_length]; omega)
      rw [forest_even (by omega)]
      omega

/-- The same for the roots of some list. -/
theorem Filled.few {n k : Nat} {roots : List Hash256} (h : Filled n roots) (lt : n < 2 ^ k) :
    roots.length ≤ k := by
  obtain ⟨xs, len, rfl⟩ := h
  exact forest_size k (len ▸ lt)

/-- The nodes of a level give its roots. -/
theorem Level.filled {n : Nat} {roots : List Hash256} {h : Hash256} (l : Level n roots h) :
    Filled n roots := by
  obtain ⟨xs, -, len, eq, -⟩ := l
  exact ⟨xs, len, eq⟩

end BtcLean.Impl.ISA.BlockRules
