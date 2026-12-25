import BtcLean.Impl.ISA.Served
import BtcLean.Impl.ISA.StackMoves

/-!
  # The loops of btcd's stack methods

  A stack method repeats one step on the stack and stops at the first error.
  The proofs of a loop are the same on both architectures.

  Checked claims:
  * If every pass moves the item at one index to the top, the loop gives the
    list of repeated moves, or it fails when they do.
  * The same holds for a loop that copies an item to the top.
-/

namespace BtcLean.Impl.ISA.StackMoves

variable {State α : Type} {step : State → State → Prop} {lib : Library State}
  {Q : Option (List α) → State → Prop} {Head : Nat → List α → State → Prop}

/-- A loop that moves the item at the index to the top. `Head k xs` describes
the state before `k` more passes, and `Q` the state at the end. -/
theorem moves_loop (i : Int)
    (stop : ∀ xs s, Head 0 xs s → Served step lib (Q (some xs)) s)
    (pass : ∀ k xs s, Head (k + 1) xs s → Served step lib (fun t =>
      (nip i xs).elim (Q none t) fun r => Head k (r.1 :: r.2) t) s)
    {k : Nat} {xs : List α} {s : State} (h : Head k xs s) :
    Served step lib (Q (moves i k xs)) s := by
  induction k generalizing xs s with
  | zero => exact stop xs s h
  | succ k ih =>
    refine (pass k xs s h).bind fun t ht => ?_
    rw [moves]
    cases eq : nip i xs with
    | none =>
      rw [eq] at ht
      exact .done ht
    | some r =>
      rw [eq] at ht
      exact ih ht

/-- A loop that copies the item at the index to the top. -/
theorem copies_loop (i : Nat)
    (stop : ∀ xs s, Head 0 xs s → Served step lib (Q (some xs)) s)
    (pass : ∀ k xs s, Head (k + 1) xs s → Served step lib (fun t =>
      xs[i]?.elim (Q none t) fun x => Head k (x :: xs) t) s)
    {k : Nat} {xs : List α} {s : State} (h : Head k xs s) :
    Served step lib (Q (copies i k xs)) s := by
  induction k generalizing xs s with
  | zero => exact stop xs s h
  | succ k ih =>
    refine (pass k xs s h).bind fun t ht => ?_
    rw [copies]
    cases eq : xs[i]? with
    | none =>
      rw [eq] at ht
      exact .done ht
    | some r =>
      rw [eq] at ht
      exact ih ht

end BtcLean.Impl.ISA.StackMoves
