import BtcLean.Impl.ISA.RV64.Chain.BlockIndex

/-!
  # The entries of a branch from the genesis block to the tip

  Checked claims:
  * `path_at`: the entry at a height.
  * `path_same`: two branches in memory with a common entry have the same entries below it.
  * `path_meets`, `path_joined`: a row that has the entries of a branch above a height, and an old
    chain from this height down, is the path of the branch if the two meet at the height.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Wide

/-- The addresses of the entries of a branch, in the order of the heights. -/
def Branch.path (es : Branch) : List Word := (es.map Prod.fst).reverse

variable {p : Permissions} {lib : Library} {cell : Word} {es fs : Branch} {i k : Nat} {m : Memory}
  {xs ys : List Word}

/-- There is one entry for each height. -/
theorem path_length : es.path.length = es.length := by simp [Branch.path]

/-- The entry at a height. -/
theorem path_at (lt : k < es.length) : es.path[k]? = some (es.below k).tip := by
  have size := length_below lt
  obtain ⟨e, rest, cut⟩ := List.exists_cons_of_length_eq_add_one size
  have at_ : es[es.length - 1 - k]? = some e := by
    rw [Branch.below] at cut
    have := congrArg (·[0]?) cut
    simpa using this
  rw [Branch.path, List.getElem?_reverse (by simpa using lt), List.getElem?_map, List.length_map,
    at_, cut]
  rfl

/-- Two branches of the same length with the same tip have the same entries. -/
theorem path_unique (one : BranchAt p es m) (two : BranchAt p fs m) (size : es.length = fs.length)
    (tip : es.tip = fs.tip) : es.path = fs.path := by
  suffices es.map Prod.fst = fs.map Prod.fst from congrArg List.reverse this
  induction es generalizing fs with
  | nil => rw [List.eq_nil_of_length_eq_zero size.symm]
  | cons e es ih =>
    obtain ⟨f, fs, rfl⟩ := List.exists_cons_of_length_eq_add_one size.symm
    have same : e.1 = f.1 := tip
    have next : Branch.tip es = Branch.tip fs := by
      rw [← one.1.previous, ← two.1.previous, same]
    rw [List.map_cons, List.map_cons, same, ih one.2 two.2 (Nat.succ.inj size) next]

/-- Two branches with a common entry have the same entries below it. -/
theorem path_same (one : BranchAt p es m) (two : BranchAt p fs m) (lt : k < es.length)
    (lt' : k < fs.length) (tip : (es.below k).tip = (fs.below k).tip) (le : i ≤ k) :
    (es.below i).tip = (fs.below i).tip := by
  have same := path_unique (one.below k) (two.below k)
    ((length_below lt).trans (length_below lt').symm) tip
  have first := path_at (es := es.below k) (k := i) (by rw [length_below lt]; omega)
  have second := path_at (es := fs.below k) (k := i) (by rw [length_below lt']; omega)
  rw [below_below le lt] at first
  rw [below_below le lt', ← same, first] at second
  exact Option.some.inj second

/-- The row `ys` has the entries of the branch `es` above the height `k`. From this height down it
has those of the row `xs`, which is the path of another branch followed by null pointers. -/
theorem path_meets {n : Nat} (live : (es.below k).tip ≠ 0#64) (one : BranchAt p es m)
    (two : BranchAt p fs m) (old : xs = (fs.path ++ List.replicate n 0#64).take es.length)
    (size : ys.length = es.length) (lt : k < es.length)
    (above : ∀ j, k < j → j < es.length → ys[j]? = some (es.below j).tip)
    (low : ∀ i ≤ k, ys[i]? = xs[i]?) (meet : ys[k]? = some (es.below k).tip) : ys = es.path := by
  have inside : k < fs.length := by
    by_contra more
    have := (low k (Nat.le_refl k)).symm.trans meet
    rw [old, List.getElem?_take, ite_eq_left lt, List.getElem?_append_right
      (by rw [path_length]; omega), List.getElem?_replicate] at this
    split_ifs at this
    exact live (Option.some.inj this).symm
  have common (i : Nat) (le : i ≤ k) : xs[i]? = some (fs.below i).tip := by
    rw [old, List.getElem?_take, ite_eq_left (by omega), List.getElem?_append_left
      (by rw [path_length]; omega), path_at (by omega)]
  have tip : (es.below k).tip = (fs.below k).tip :=
    Option.some.inj (meet.symm.trans ((low k (Nat.le_refl k)).trans (common k (Nat.le_refl k))))
  refine List.ext_getElem? fun j => ?_
  by_cases inside' : j < es.length
  · rw [path_at inside']
    rcases Nat.lt_or_ge k j with more | le
    · exact above j more inside'
    · rw [low j le, common j le, path_same one two lt inside tip le]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [path_length]; omega)]

/-- The same claim. The entries are not null because the program never reads the null address. -/
theorem path_joined {n : Nat} (host : Host p lib cell m) (one : BranchAt p es m)
    (two : BranchAt p fs m) (old : xs = (fs.path ++ List.replicate n 0#64).take es.length)
    (size : ys.length = es.length) (lt : k < es.length)
    (above : ∀ j, k < j → j < es.length → ys[j]? = some (es.below j).tip)
    (low : ∀ i ≤ k, ys[i]? = xs[i]?) (meet : ys[k]? = some (es.below k).tip) : ys = es.path :=
  path_meets ((one.below k).live host fun none => by
    have := length_below lt
    rw [none] at this
    exact absurd this (by simp)) one two old size lt above low meet

end BtcLean.Impl.ISA.RV64.Chain
