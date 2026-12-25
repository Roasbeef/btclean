import BtcLean.Impl.ISA.RV64.CoreEvalBetween

/-!
  # The execution data of EvalScript on RV64

  The caller passes an object for facts that later calls need.
  OP_CODESEPARATOR stores its position there. The signature opcodes of a
  tapscript also change the signature budget and a stored hash. The object
  lies on the shared stack, in the frame of the caller.

  Checked claims:
  * `EvalExec.at_`: the contract does not depend on the position of the reader.
  * `EvalExec.held`: the execution data of a tapscript survives every step
    that changes only the frame, the script stack, the status and the blocks
    of EvalScript.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open CoreSpend
open BtcLean.Script (ExecState)

/-- The part of the execution data that EvalScript may change. -/
structure EvalExec (S : Word × Nat) (E : EvalCall) : Prop where
  /-- It lies on the shared stack. -/
  inside : Part (E.exec, E.execSize) S
  /-- It is not in the frame. -/
  apart : Apart E.range (E.exec, E.execSize)
  /-- It is not in the header of the script stack. -/
  vec : Apart (E.exec, E.execSize) (E.vec, 24)
  /-- The caller lets the function change it. -/
  listed : (E.exec, E.execSize) ∈ E.blocks
  /-- For a tapscript it does not contain the status word. -/
  err : E.version = 3#64 → Apart (E.exec, E.execSize) (E.err, 4)
  /-- It is aligned. -/
  even : E.exec.toNat % 8 = 0

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base start m heap : Memory}
  {E : EvalCall} {mine rs : List (Word × Nat)} {k : Nat} {s : ExecState}

/-- The facts do not depend on the position of the reader. -/
theorem EvalExec.at_ (h : EvalExec S E) (z : Word) :
    EvalExec S { E with cursor := z } :=
  ⟨h.inside, h.apart, h.vec, h.listed, h.err, h.even⟩

/-- The changes `rs` may name the frame, the headers of the script stack, the
status word and blocks of EvalScript. -/
theorem EvalExec.held (h : EvalExec S E) (work : HeapWork H S base m mine k)
    (keep : H.Keeps rs m heap)
    (listed : ∀ r ∈ rs, r = E.range ∨ r = (E.vec, 24) ∨ r = (E.err, 4) ∨ r ∈ mine)
    (now : E.version = 3#64 → ExecHeld start m E.exec E.single s) :
    E.version = 3#64 → ExecHeld start heap E.exec E.single s := by
  intro tap
  have size : E.execSize = 121 := ite_eq_left tap
  have inside := h.inside
  have frame := h.apart
  have vec := h.vec
  have err := h.err tap
  rw [size] at inside frame vec err
  refine (now tap).keeps keep (work.owned (r := (E.exec, 121)) ⟨S, List.mem_cons_self, inside⟩)
    fun r mem => ?_
  rcases listed r mem with rfl | rfl | rfl | own
  · exact frame
  · exact vec.symm
  · exact err.symm
  · exact (work.away r own).mono_right inside

end BtcLean.Impl.ISA.RV64.CoreEval
