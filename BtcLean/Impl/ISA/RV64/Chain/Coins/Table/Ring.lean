import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
# The list of changed entries of a coin cache

The entries with a flag form a ring together with a sentinel in the cache object. Each member
has the address of the member before it at 40 and the address of the next one at 48.

Checked claims:

* `ring_split`: a ring is two pieces that meet in one member.
* `Links.turn`: the last pointer of a piece can lead to another member.
* `Links.added`, `Links.removed`: a new last member, and a ring without one of its members.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The address of the next member. -/
abbrev nextLink (m : Memory) (x : Word) : Word := readLE m (x + 48#64) 8

/-- The address of the member before. -/
abbrev lastLink (m : Memory) (x : Word) : Word := readLE m (x + 40#64) 8

/-- The members `ls` between `a` and `z`. -/
def Links (m : Memory) : Word → List Word → Word → Prop
  | a, [], z => nextLink m a = z ∧ lastLink m z = a
  | a, b :: bs, z => nextLink m a = b ∧ lastLink m b = a ∧ Links m b bs z

variable {m heap : Memory} {a y z w : Word} {ls xs ys : List Word}

/-- Two pieces that meet in one member. -/
theorem links_split : Links m a (xs ++ y :: ys) z ↔ Links m a xs y ∧ Links m y ys z := by
  induction xs generalizing a with
  | nil => simp only [List.nil_append, Links, and_assoc]
  | cons x xs ih => simp only [List.cons_append, Links, ih, and_assoc]

/-- A piece depends only on its pointers. -/
theorem Links.same (h : Links m a ls z) (next : ∀ x ∈ a :: ls, nextLink heap x = nextLink m x)
    (last : ∀ x ∈ ls ++ [z], lastLink heap x = lastLink m x) : Links heap a ls z := by
  induction ls generalizing a with
  | nil => exact ⟨(next a (.head _)).trans h.1, (last z (.head _)).trans h.2⟩
  | cons b bs ih => exact ⟨(next a (.head _)).trans h.1, (last b (.head _)).trans h.2.1,
      ih h.2.2 (fun x mem => next x (.tail _ mem)) fun x mem => last x (.tail _ mem)⟩

/-- The pointer of the last member of a piece leads to `w`. -/
theorem Links.turn (h : Links m a xs y) (once : (a :: xs).Nodup)
    (next : ∀ x ∈ a :: xs, x ≠ xs.getLastD a → nextLink heap x = nextLink m x)
    (last : ∀ x ∈ xs, lastLink heap x = lastLink m x) (here : nextLink heap (xs.getLastD a) = w)
    (back : lastLink heap w = xs.getLastD a) : Links heap a xs w := by
  induction xs generalizing a with
  | nil => exact ⟨here, back⟩
  | cons b bs ih =>
    rw [List.getLastD_cons] at here back next
    have ne : a ≠ bs.getLastD b := fun eq => by
      refine (List.nodup_cons.mp once).1 ?_
      rw [eq]
      rcases List.eq_nil_or_concat bs with rfl | ⟨zs, w, rfl⟩ <;> simp
    exact ⟨(next a (.head _) ne).trans h.1, (last b (.head _)).trans h.2.1,
      ih h.2.2 (List.nodup_cons.mp once).2 (fun x mem => next x (.tail _ mem))
        (fun x mem => last x (.tail _ mem)) here back⟩

/-- The two neighbours of a member. -/
theorem Links.around (h : Links m a (xs ++ y :: ys) z) :
    lastLink m y = xs.getLastD a ∧ nextLink m y = ys.headD z ∧
      nextLink m (xs.getLastD a) = y ∧ lastLink m (ys.headD z) = y := by
  obtain ⟨one, two⟩ := links_split.mp h
  have first : nextLink m (xs.getLastD a) = y ∧ lastLink m y = xs.getLastD a := by
    clear two h
    induction xs generalizing a with
    | nil => exact one
    | cons b bs ih =>
      rw [List.getLastD_cons]
      exact ih one.2.2
  have second : nextLink m y = ys.headD z ∧ lastLink m (ys.headD z) = y := by
    cases ys with
    | nil => exact two
    | cons w ws => exact ⟨two.1, two.2.1⟩
  exact ⟨first.2, second.1, first.1, second.2⟩

/-- The last member of a ring. -/
theorem Links.end (h : Links m a ls z) :
    lastLink m z = ls.getLastD a ∧ nextLink m (ls.getLastD a) = z := by
  induction ls generalizing a with
  | nil => exact ⟨h.2, h.1⟩
  | cons b bs ih =>
    rw [List.getLastD_cons]
    exact ih h.2.2

/-- A new last member `y`. -/
theorem Links.added (h : Links m a ls z) (once : (a :: ls).Nodup)
    (next : ∀ x ∈ a :: ls, x ≠ ls.getLastD a → nextLink heap x = nextLink m x)
    (last : ∀ x ∈ ls, lastLink heap x = lastLink m x) (here : nextLink heap (ls.getLastD a) = y)
    (back : lastLink heap y = ls.getLastD a) (top : nextLink heap y = z)
    (low : lastLink heap z = y) : Links heap a (ls ++ [y]) z :=
  links_split.mpr ⟨h.turn once next last here back, top, low⟩

/-- The ring without the member `y`. -/
theorem Links.removed (h : Links m a (xs ++ y :: ys) z) (once : (a :: xs).Nodup)
    (next : ∀ x ∈ a :: (xs ++ ys), x ≠ xs.getLastD a → nextLink heap x = nextLink m x)
    (last : ∀ x ∈ xs ++ ys ++ [z], x ≠ ys.headD z → lastLink heap x = lastLink m x)
    (free : ys.headD z ∉ xs) (rest : (ys ++ [z]).Nodup) (gap : xs.getLastD a ∉ ys)
    (here : nextLink heap (xs.getLastD a) = ys.headD z)
    (back : lastLink heap (ys.headD z) = xs.getLastD a) : Links heap a (xs ++ ys) z := by
  obtain ⟨one, two⟩ := links_split.mp h
  have first : Links heap a xs (ys.headD z) := by
    refine one.turn once (fun x mem => next x ?_) (fun x mem => last x ?_ ?_) here back
    · simp only [List.mem_cons, List.mem_append] at mem ⊢
      tauto
    · simp [mem]
    · exact fun eq => free (eq ▸ mem)
  cases ys with
  | nil => simpa using first
  | cons w ws =>
    refine links_split.mpr ⟨first, two.2.2.same (fun x mem => next x ?_ ?_) fun x mem => ?_⟩
    · simp only [List.mem_cons, List.mem_append] at mem ⊢
      tauto
    · exact fun eq => gap (eq ▸ mem)
    · refine last x ?_ fun eq => (List.nodup_cons.mp rest).1 (show w ∈ ws ++ [z] from
        (show x = w from eq) ▸ mem)
      simp only [List.mem_cons, List.mem_append] at mem ⊢
      tauto

end BtcLean.Impl.ISA.RV64.Chain
