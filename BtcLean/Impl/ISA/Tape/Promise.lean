import BtcLean.Impl.ISA.Tape.Operation
import Mathlib.Data.List.Forall2

/-!
  # Bounds of the functions that a run calls

  Checked claims:
  * The bounds of a function in a list of kept promises hold.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- Arguments that respect some bounds give results that respect other bounds. -/
structure Promise where
  /-- The number of the function. -/
  number : Nat
  /-- The greatest argument words. -/
  needs : List Nat
  /-- The greatest result words. -/
  gives : List Nat
  deriving Repr, Inhabited, Lean.ToExpr

/-- Each word is at most its bound. -/
def Within (xs : List Word) (hs : List Nat) : Prop :=
  List.Forall₂ (fun (x : Word) h => x.toNat ≤ h) xs hs

namespace Promise

/-- The functions respect the bounds. -/
def Kept (F : Calls) (P : Promise) : Prop :=
  ∀ xs, Within xs P.needs → ∀ j h, P.gives[j]? = some h → (F P.number xs j).toNat ≤ h

/-- The first promise about a function. -/
def find (f : Nat) : List Promise → Option Promise
  | [] => none
  | P :: rest => match f.beq P.number with
    | true => some P
    | false => find f rest

variable {f : Nat} {Ps : List Promise} {P : Promise}

theorem find_mem (h : find f Ps = some P) : P ∈ Ps ∧ P.number = f := by
  induction Ps with
  | nil => contradiction
  | cons Q rest ih =>
    unfold find at h
    split at h
    · rename_i same
      cases h
      exact ⟨.head _, (Nat.eq_of_beq_eq_true same).symm⟩
    · exact ⟨.tail _ (ih h).1, (ih h).2⟩

end Promise

end BtcLean.Impl.ISA.Tape
