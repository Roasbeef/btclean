import BtcLean.Impl.ISA.RV64.Chain.Go.Slots

/-!
  # The links of a list of Go's container/list

  The elements of a list lie on a ring. The first word of an element points to
  the next one, and the second word points to the one before. The list itself
  closes the ring.

  Checked claims:
  * `Ring.same`: the ring stays while its links do.
  * `ring_split`: a ring that goes through an element has two parts.
  * `Ring.first` and `Ring.last`: the ends of the ring.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The elements `xs` are between `p` and `e`. -/
def Ring (m : Memory) : Word → List Word → Word → Prop
  | p, [], e => readLE m p 8 = e ∧ readLE m (e + 8#64) 8 = p
  | p, x :: xs, e => readLE m p 8 = x ∧ readLE m (x + 8#64) 8 = p ∧ Ring m x xs e

variable {m heap : Memory} {p e x : Word} {xs ys : List Word}

/-- Unchanged links keep the ring. -/
theorem Ring.same (h : Ring m p xs e) (one : readLE heap p 8 = readLE m p 8)
    (inner : ∀ x ∈ xs, Same (x, 16) m heap)
    (two : readLE heap (e + 8#64) 8 = readLE m (e + 8#64) 8) : Ring heap p xs e := by
  induction xs generalizing p with
  | nil => exact ⟨one.trans h.1, two.trans h.2⟩
  | cons x xs ih =>
    have at_ := inner x (.head _)
    exact ⟨one.trans h.1, (at_.read (by region)).trans h.2.1,
      ih h.2.2 (at_.read (by region)) fun y mem => inner y (.tail _ mem)⟩

/-- The parts of a ring before and behind an element. -/
theorem ring_split : Ring m p (xs ++ x :: ys) e ↔ Ring m p xs x ∧ Ring m x ys e := by
  induction xs generalizing p with
  | nil => simp only [List.nil_append, Ring, and_assoc]
  | cons y xs ih => simp only [List.cons_append, Ring, ih, and_assoc]

/-- The first word points to the first element. -/
theorem Ring.first (h : Ring m p xs e) : readLE m p 8 = xs.headD e := by
  cases xs with
  | nil => exact h.1
  | cons x xs => exact h.1

/-- The second word points to the last element. -/
theorem Ring.last (h : Ring m p xs e) : readLE m (e + 8#64) 8 = xs.getLastD p := by
  induction xs generalizing p with
  | nil => exact h.2
  | cons x xs ih =>
    rw [ih h.2.2]
    cases xs <;> rfl

end BtcLean.Impl.ISA.RV64.Go
