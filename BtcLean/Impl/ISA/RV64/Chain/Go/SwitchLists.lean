import BtcLean.Impl.ISA.RV64.Chain.Go.ListAt

/-!
  # The lists of a reorganization

  The functions of a reorganization walk over two lists of block nodes. One has the blocks
  to detach, and the other one has the blocks to attach.

  Checked claims:
  * `ListAt.step`: an element of a list and the link to the next one.
  * `ListAt.start`: a walk starts with the first element.
  * `ListAt.stop`: a walk ends behind the last element.
  * `SwitchLists.same`: unchanged memory keeps the lists.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The element with this index, or nil at the end. -/
def cursor (xs : List Word) (k : Nat) : Word := (xs.drop k).headD 0#64

variable {m : Memory} {l v : Word} {xs vs : List Word} {k : Nat}

/-- Each element has the next link and a value. -/
private theorem ring_step {p e x : Word} (h : Ring m p xs e) (at_ : xs[k]? = some x) :
    readLE m x 8 = (xs.drop (k + 1)).headD e := by
  induction xs generalizing p k with
  | nil => simp at at_
  | cons y ys ih =>
    cases k with
    | zero =>
      obtain rfl : y = x := by simpa using at_
      exact h.2.2.first
    | succ k => exact ih h.2.2 (by simpa using at_)

/-- An element of the list. The link goes to the next element, or to the list object behind
the last one. -/
theorem ListAt.step (h : ListAt m l xs vs) (at_ : vs[k]? = Option.some v) :
    ∃ x ∈ xs, cursor xs k = x ∧ x ≠ 0#64 ∧ ElementAt m l x v ∧
      (readLE m x 8 = l ∧ cursor xs (k + 1) = 0#64 ∨
        readLE m x 8 = cursor xs (k + 1) ∧ cursor xs (k + 1) ≠ l) := by
  have size := h.values.length_eq
  obtain ⟨lt, value⟩ := List.getElem?_eq_some_iff.mp at_
  have lt' : k < xs.length := by omega
  have elem := h.values.get lt' lt
  simp only [List.get_eq_getElem, value] at elem
  have mem := List.getElem_mem lt'
  have cur (j : Nat) (less : j < xs.length) : cursor xs j = xs[j] := by
    rw [cursor, List.drop_eq_getElem_cons less, List.headD_cons]
  have next := ring_step h.ring (List.getElem?_eq_getElem lt')
  refine ⟨xs[k], mem, cur k lt', h.some _ mem, elem, ?_⟩
  by_cases last : k + 1 < xs.length
  · refine .inr ⟨?_, ?_⟩
    · rw [next, cur _ last, List.drop_eq_getElem_cons last, List.headD_cons]
    · rw [cur _ last]
      intro same
      have far := h.away _ (mem_elements (List.getElem_mem last))
      have hit : Hits (l, 48) l := by simp only [Hits, BitVec.sub_self]; decide
      rw [same] at far
      exact far l hit (by simp only [Hits, BitVec.sub_self]; decide)
  · have none : xs.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
    exact .inl ⟨by rw [next, none, List.headD_nil], by rw [cursor, none, List.headD_nil]⟩

/-- The walk ends behind the last element. -/
theorem ListAt.stop (h : ListAt m l xs vs) (at_ : vs.length ≤ k) : cursor xs k = 0#64 := by
  rw [cursor, List.drop_eq_nil_of_le (h.values.length_eq ▸ at_), List.headD_nil]

/-- The walk starts with the first element. -/
theorem ListAt.start (h : ListAt m l xs vs) (some : vs ≠ []) (few : vs.length < 2 ^ 64) :
    readLE m l 8 = cursor xs 0 ∧ readLE m (l + 40#64) 8 ≠ 0#64 := by
  have size := h.values.length_eq
  have pos := List.length_pos_iff.mpr some
  refine ⟨?_, ?_⟩
  · cases xs with
    | nil => simp at size; omega
    | cons x xs => exact h.ring.first
  · rw [h.size, size]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt few, BitVec.toNat_ofNat] at this
    omega

/-- The ranges of two lists. -/
def listRanges (D L : Word) (ds ls : List Word) : List (Word × Nat) :=
  (D, 48) :: (L, 48) :: (elements ds ++ elements ls)

/-- The lists at `D` and `L` have the elements `ds` and `ls` with the nodes `vs` and
`ws`. -/
structure SwitchLists (G : Program) (m : Memory) (D L : Word) (ds ls vs ws : List Word) :
    Prop where
  /-- The blocks to detach. -/
  one : ListAt m D ds vs
  /-- The blocks to attach. -/
  two : ListAt m L ls ws
  /-- The program can read them. -/
  shown : ∀ r ∈ listRanges D L ds ls, Shown G.p.readable 8 r
  /-- The list pointers are not nil. -/
  some : D ≠ 0#64 ∧ L ≠ 0#64

/-- Unchanged memory keeps the lists. -/
theorem SwitchLists.same {G : Program} {heap : Memory} {D L : Word} {ds ls vs ws : List Word}
    (h : SwitchLists G m D L ds ls vs ws) (same : ∀ r ∈ listRanges D L ds ls, Same r m heap) :
    SwitchLists G heap D L ds ls vs ws where
  one := h.one.same (same _ (.head _)) fun r mem =>
    same r (.tail _ (.tail _ (List.mem_append_left _ mem)))
  two := h.two.same (same _ (.tail _ (.head _))) fun r mem =>
    same r (.tail _ (.tail _ (List.mem_append_right _ mem)))
  shown := h.shown
  some := h.some

end BtcLean.Impl.ISA.RV64.Go
