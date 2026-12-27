import BtcLean.Impl.ISA.RV64.Chain.Active.BranchPath
import BtcLean.Impl.ISA.RV64.Chain.Active.FindFork
import BtcLean.Impl.ISA.RV64.Chain.MostWork.SelectionAt

/-!
  # The common part of the active chain and a branch

  Checked claims:
  * `ForkOf.common`: if two branches in memory have the same first block, the last common entry
    ends the common part of the two.
  * `path_previous`, `path_height`: the program can go down a branch of known entries.
  * `path_inj`: the entries of a branch are different from each other.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {S : Word × Nat} {K : ChainPlace}
  {V : ChainView} {es fs : Branch} {m : Memory} {x e : Word} {a k : Nat}

/-- The active chain and the branch `bs` have the same first `a` entries, and no common entry
above them. -/
structure Common (active : List Word) (bs : Branch) (a : Nat) : Prop where
  /-- There is a common entry. -/
  some : 0 < a
  /-- The active chain has these entries. -/
  left : a ≤ active.length
  /-- So has the branch. -/
  right : a ≤ bs.length
  /-- They are the same. -/
  same : active.take a = bs.path.take a
  /-- The entries above differ. -/
  above : ∀ j, a ≤ j → j < bs.length → active[j]? ≠ bs.path[j]?

/-- The last common entry of two branches with the same first block ends their common part. -/
theorem ForkOf.common (fork : ForkOf es fs.path x) (one : BranchAt p es m) (two : BranchAt p fs m)
    (left : es ≠ []) (right : fs ≠ []) (first : (es.below 0).tip = (fs.below 0).tip) :
    ∃ a, Common fs.path es a ∧ x = (es.below (a - 1)).tip := by
  have pos := List.length_pos_iff.mpr left
  have pos' := List.length_pos_iff.mpr right
  rcases fork with ⟨_, none⟩ | ⟨k, lt, same, at_, above⟩
  · exact absurd (by rw [path_at pos', first]) (none 0 pos)
  have inside : k < fs.length := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    rwa [path_length] at this
  have meet : (es.below k).tip = (fs.below k).tip := by
    rw [path_at inside, same] at at_
    exact (Option.some.inj at_).symm
  refine ⟨k + 1, ⟨Nat.succ_pos k, by rw [path_length]; omega, lt, ?_, fun j low less => ?_⟩, same⟩
  · refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with low
    · rw [path_at (by omega), path_at (by omega), path_same one two lt inside meet (by omega)]
    · rfl
  · rw [path_at less]
    exact above j low less

/-- The entry before a known entry of a branch. -/
theorem path_previous (branch : BranchAt p es m) (here : SelectionAt p H S K V m)
    (known : ∀ e ∈ es.path, e ∈ K.known) (lt : k + 1 < es.length) :
    K.tree.prev (es.below (k + 1)).tip = (es.below k).tip := by
  have mem : (es.below (k + 1)).tip ∈ es.path := List.mem_of_getElem? (path_at lt)
  have entry := here.entries _ (known _ mem)
  have at_ := branch.below (k + 1)
  have size := length_below lt
  obtain ⟨f, rest, cut⟩ := List.exists_cons_of_length_eq_add_one size
  have lower : es.below k = rest := by
    rw [← below_below (Nat.le_succ k) lt, cut, below_cons (by
      rw [cut, List.length_cons] at size
      omega)]
    have top := below_top (es := rest)
    rwa [show rest.length - 1 = k by rw [cut, List.length_cons] at size; omega] at top
  rw [cut] at at_ entry ⊢
  rw [lower, ← entry.prev]
  exact at_.1.previous

/-- The height of a known entry of a branch. -/
theorem path_height (branch : BranchAt p es m) (lt : k < es.length) :
    readLE m ((es.below k).tip + 24#64) 4 = BitVec.ofNat 64 k := by
  have at_ := branch.below k
  have size := length_below lt
  obtain ⟨f, rest, cut⟩ := List.exists_cons_of_length_eq_add_one size
  rw [cut] at at_ ⊢
  rw [show k = rest.length by rw [cut, List.length_cons] at size; omega]
  exact at_.1.height

/-- The entries of a branch are different from each other. -/
theorem path_inj {i j : Nat} (branch : BranchAt p es m) (one : es.path[i]? = some x)
    (two : es.path[j]? = some x) : i = j := by
  have lt := (List.getElem?_eq_some_iff.mp one).1
  have lt' := (List.getElem?_eq_some_iff.mp two).1
  rw [path_length] at lt lt'
  rw [path_at lt] at one
  rw [path_at lt'] at two
  have first := path_height branch lt
  rw [Option.some.inj one, ← Option.some.inj two, path_height branch lt'] at first
  obtain ⟨e, rest, cut⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
    (Nat.zero_lt_of_lt lt))
  have short : rest.length < 2 ^ 31 := (cut ▸ branch).1.small
  have size : es.length = rest.length + 1 := by rw [cut, List.length_cons]
  have := congrArg BitVec.toNat first
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

end BtcLean.Impl.ISA.RV64.Chain
