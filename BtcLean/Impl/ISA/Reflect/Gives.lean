import BtcLean.Impl.ISA.Reflect.Expr

/-!
  # Comparison with a recorded result

  The generator records a list of expressions. A comparison shows that a
  computation returns this list.

  Checked claims:

  * after a successful comparison, the computation returns the recorded list
-/

namespace BtcLean.Impl.ISA.Reflect

/-- Two lists of expressions are the same. -/
def sameList : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => match a.beq b with
    | true => sameList as bs
    | false => false
  | _, _ => false

/-- Lists that compare equal are equal. -/
theorem eq_of_sameList : ∀ {a b : List Expr}, sameList a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by contradiction
  | _ :: _, [], h => by contradiction
  | a :: as, b :: bs, h => by
    unfold sameList at h
    split at h
    · rename_i same
      rw [Expr.eq_of_beq same, eq_of_sameList h]
    · contradiction

/-- A computation has the given result. -/
def gives (r : Result (List Expr)) (es : List Expr) : Bool := match r with
  | .ok l => sameList l es
  | _ => false

/-- After a successful comparison, the computation returns the given list. -/
theorem eq_of_gives {r : Result (List Expr)} {es : List Expr} (h : gives r es = true) :
    r = .ok es := by
  unfold gives at h
  split at h
  · rw [eq_of_sameList h]
  · contradiction

end BtcLean.Impl.ISA.Reflect
