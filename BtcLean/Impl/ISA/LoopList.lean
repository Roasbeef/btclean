import BtcLean.Script.Interpreter.Properties
import BtcLean.Impl.ISA.LoopPlace

/-!
  # The list of scripts of one spend

  btcd's engine runs a list of scripts. Each script starts with the stack that
  the one before it left. This module does not depend on the architecture.

  Checked claims:
  * To skip an empty script does not change the result.
  * The heap that all scripts need is the sum of the single needs.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Script (Context ExecState ScriptError)
open BtcLean.Script.Interpreter (run run_nil)

/-- The scripts of the engine: the bytes, the address and the capacity of each
one. -/
abbrev Scripts := Nat → List UInt8 × Word × Nat

/-- The script that comes next if the index is `n`. One empty script is
skipped. -/
def nextIndex (S : Scripts) (n k : Nat) : Nat := if n < k ∧ (S n).1 = [] then n + 1 else n

/-- The scripts from the number `i` to the end of the list. -/
def scriptsFrom (S : Scripts) (i k : Nat) : List (List UInt8) :=
  (List.range' i (k - i)).map fun n => (S n).1

/-- The Script rule for a list of scripts. Each one starts with the stack of the
one before it, and with an empty altstack. -/
def evalList (ctx : Context) : List (List UInt8) → List (List UInt8) →
    Except ScriptError (List (List UInt8))
  | [], stack => .ok stack
  | script :: rest, stack =>
    match run { ctx with script := script } script (.initial stack 0) with
    | .error e => .error e
    | .ok st => evalList ctx rest st.stack

/-- The heap for the scripts from the number `i` on, with `c` more for each
one. -/
def budget (S : Scripts) (fee c i k : Nat) : Nat :=
  ((scriptsFrom S i k).map fun s => s.length * fee + c).sum

variable {S : Scripts} {i n k fee c : Nat} {ctx : Context} {stack : List (List UInt8)}

/-- The first of these scripts. -/
theorem scripts_cons (lt : i < k) : scriptsFrom S i k = (S i).1 :: scriptsFrom S (i + 1) k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
  unfold scriptsFrom
  rw [show i + d + 1 - i = d + 1 by omega, show i + d + 1 - (i + 1) = d by omega,
    List.range'_succ, List.map_cons]

/-- No script is left. -/
theorem scripts_nil (le : k ≤ i) : scriptsFrom S i k = [] := by
  unfold scriptsFrom
  rw [Nat.sub_eq_zero_of_le le]
  rfl

/-- The need of the first of these scripts. -/
theorem budget_cons (lt : i < k) :
    budget S fee c i k = (S i).1.length * fee + c + budget S fee c (i + 1) k := by
  unfold budget
  rw [scripts_cons lt, List.map_cons, List.sum_cons]

/-- Later scripts need less. -/
theorem budget_le (le : i ≤ n) : budget S fee c n k ≤ budget S fee c i k := by
  induction le with
  | refl => exact le_rfl
  | @step n _ ih =>
    refine Nat.le_trans ?_ ih
    by_cases lt : n < k
    · rw [budget_cons lt]
      exact Nat.le_add_left _ _
    · rw [budget, scripts_nil (by omega)]
      exact Nat.zero_le _

/-- An empty script leaves the stack as it is. -/
theorem evalList_empty (rest : List (List UInt8)) :
    evalList ctx ([] :: rest) stack = evalList ctx rest stack := by
  rw [evalList, run_nil]
  rfl

/-- Step skips an empty script, and the result is the same. -/
theorem evalList_next :
    evalList ctx (scriptsFrom S (nextIndex S n k) k) stack =
      evalList ctx (scriptsFrom S n k) stack := by
  unfold nextIndex
  split
  · rename_i empty
    rw [scripts_cons empty.1, empty.2, evalList_empty]
  · rfl

/-- If the list has no two empty scripts in a row, then the next script is not
empty. -/
theorem next_solid (solid : ∀ i, i + 1 < k → (S i).1 = [] → (S (i + 1)).1 ≠ [])
    (lt : nextIndex S n k < k) : (S (nextIndex S n k)).1 ≠ [] := by
  unfold nextIndex at *
  split at lt
  · rename_i empty
    rw [ite_eq_left empty]
    exact solid n lt empty.2
  · rename_i some
    rw [ite_eq_right some]
    exact fun empty => some ⟨lt, empty⟩

end BtcLean.Impl.ISA.Loop
