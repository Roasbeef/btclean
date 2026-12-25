import BtcLean.Impl.ISA.X86.InterpreterClosedWord
import BtcLean.Impl.ISA.X86.InterpreterFrame

/-!
  # New conditionals in the frame on x86-64

  OP_IF, OP_NOTIF, OP_ELSE and OP_ENDIF change the list of open conditionals.
  Bitcoin Core keeps two numbers for this list, and each has its own local
  variable.

  Checked claims:
  * `Between.branch`: after stores to these two variables the state is in
    place for the new list.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ConditionStack ExecState)
open StackBlock (spots)

variable {bits : List Bool} {n : Nat}

/-- The first false conditional is one of the open ones. -/
theorem firstFalse_le (size : bits.length = n + 1) :
    ∀ k, (ConditionStack.ofList bits).firstFalse = some k → k ≤ n := by
  intro k eq
  have := (List.findIdx?_eq_some_iff_findIdx_eq.mp eq).1
  rw [List.length_reverse, size] at this
  omega

/-- The position of the first false conditional fits in the low half of a
register. -/
theorem closedWord_low (few : bits.length ≤ 10000) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (closedWord (.ofList bits))) =
      closedWord (.ofList bits) := by
  rw [closedWord]
  cases eq : (ConditionStack.ofList bits).firstFalse with
  | none => exact noneSame
  | some k =>
    have := (List.findIdx?_eq_some_iff_findIdx_eq.mp eq).1
    rw [List.length_reverse] at this
    exact Counts.low (by omega)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs : Word} {E : EvalCall} {mine : List (Word × Nat)} {k : Nat}
  {s : ExecState} {L : Layout}

/-- Stores to the two variables for the conditionals lead to the state with
the new list. -/
theorem Between.branch (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine k m s L)
    (keep : Changes (spots E.sp [(96#64, 4), (112#64, 4)]) m heap)
    (depth : readLE heap (E.sp + 96#64) 4 = word bits.length)
    (closed : readLE heap (E.sp + 112#64) 4 = closedWord (.ofList bits)) :
    Between H S base start E mine k heap { s with conditions := bits } L := by
  have skip (o : Word) (i : Nat)
      (far : ∀ a ∈ [((96#64 : Word), 4), (112#64, 4)], SlotsApart a (o, i)) :
      readLE heap (E.sp + o) i = readLE m (E.sp + o) i :=
    keep.read (Clear.apart (r := (E.sp + o, i)) fun q mem =>
      spots_apart (zs := [(o, i)]) (fun a mem z mem' => List.mem_singleton.mp mem' ▸ far a mem) q
        mem _ (by simp [spots]))
  exact h.frame (s' := { s with conditions := bits }) (qs := []) fixed exec
    (by rwa [List.append_nil]) (by decide) (by decide) (by simp)
    ((skip _ _ (by decide)).trans (h.stage.cells (88#64, 8, (E.during s L).codeStart)
      (by simp [EvalCall.cells]))) depth ((skip _ _ (by decide)).trans h.stage.count)
    ((skip _ _ (by decide)).trans (h.stage.cells (108#64, 4, word s.opcodePosition)
      (by simp [EvalCall.cells, EvalCall.during]))) closed rfl rfl h.within

end BtcLean.Impl.ISA.X86.Interpreter
