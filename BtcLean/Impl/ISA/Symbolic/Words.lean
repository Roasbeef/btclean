import BtcLean.Impl.ISA.Symbolic.Term

/-!
  # Lists of expressions for arrays of words

  The specification of a hash function keeps the message schedule and the
  state in arrays of words. A list of expressions describes such an array.

  Checked claims:
  * Reading and replacing an element agree with the array operations.
-/

namespace BtcLean.Impl.ISA.Symbolic

/-- The expressions have the values of the array elements. -/
structure Words (t : Table) (A : Assignment) (ws : Array UInt32) (es : List Expr) : Prop where
  /-- Both have the same number of elements. -/
  size : es.length = ws.size
  /-- Each expression has the value of its element. -/
  den : ∀ i, A.den t (nth (.const 0) i es) = ws[i]!.toBitVec

namespace Words

variable {t : Table} {A : Assignment} {ws : Array UInt32} {es : List Expr} {e : Expr} {w : UInt32}

private theorem length_update {α : Type} (a : α) (l : List α) (i : Nat) :
    (update a i l).length = l.length := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons b rest ih => cases i <;> simp [update, ih]

private theorem nth_set {α : Type} (d a : α) (l : List α) (i j : Nat) :
    nth d j (update a i l) = if i = j ∧ i < l.length then a else nth d j l := by
  induction l generalizing i j with
  | nil => cases i <;> cases j <;> simp [update, nth]
  | cons b rest ih => cases i <;> cases j <;> simp [update, nth, ih]

/-- Replace an element. -/
theorem set (h : Words t A ws es) (i : Nat) (new : A.den t e = w.toBitVec) :
    Words t A (ws.set! i w) (update e i es) where
  size := by simp [length_update, h.size]
  den j := by
    rw [nth_set, h.size]
    by_cases hit : i = j ∧ i < ws.size
    · obtain ⟨rfl, lt⟩ := hit
      simp [lt, new]
    · rw [ite_eq_right hit, h.den]
      congr 1
      simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds]
      by_cases eq : i = j
      · subst eq
        have out : ¬i < ws.size := fun lt => hit ⟨rfl, lt⟩
        simp [out]
      · simp [eq]

/-- Zeros describe a fresh array. -/
theorem zeros (n : Nat) : Words t A (Array.replicate n 0) (List.replicate n (.const 0)) where
  size := by simp
  den i := by
    have left : nth (.const 0) i (List.replicate n (.const 0)) = Expr.const 0 := by
      induction n generalizing i with
      | zero => cases i <;> rfl
      | succ n ih => cases i with
        | zero => rfl
        | succ i => exact ih i
    rw [left]
    by_cases lt : i < n
    · rw [getElem!_pos _ _ (by simpa using lt)]
      simp [Assignment.den, Expr.den, Expr.const, Bits.den]
    · rw [getElem!_neg _ _ (by simpa using lt)]
      rfl

end Words

end BtcLean.Impl.ISA.Symbolic
