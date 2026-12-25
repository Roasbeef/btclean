import BtcLean.Impl.ISA.RV64.CoreCallSite
import BtcLean.Impl.ISA.RV64.CoreEvalStage

/-!
  # The registers of EvalScript between two steps on RV64

  Eleven registers hold addresses and local variables of the loop. The
  body saves them only once, so every call must restore them.

  Checked claims:
  * A callee returns to the body with these registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.EvalImages
open CoreSha (saved)
open CoreSpend

/-- The linked entry of EvalScript. -/
abbrev evalEntry : Word := coreRV64EvalScriptBase

/-- The registers hold the local variables. -/
def EvalHold (E : EvalCall) (r : Nat → Word) : Prop := ∀ v ∈ E.live, r v.1 = v.2

/-- The registers that hold them. -/
def evalKept : List Nat := [2, 3, 4, 9, 18, 19, 21, 22, 23, 24, 27]

variable {pc : Word} {E : EvalCall} {g r t : Nat → Word} {v : State}

/-- The local variables stay if these registers are the same. -/
theorem EvalHold.keep (h : EvalHold E r) (same : ∀ j ∈ evalKept, t j = r j) : EvalHold E t :=
  fun v mem => (same v.1 (List.mem_map_of_mem (f := Prod.fst) mem)).trans (h v mem)

/-- The local variables one by one. -/
theorem EvalHold.all (h : EvalHold E r) : r 2 = E.sp ∧ r 3 = E.g 3 ∧ r 4 = E.g 4 ∧
    r 9 = E.vec ∧ r 18 = E.script ∧ r 19 = E.err ∧ r 21 = E.version ∧ r 22 = E.version ∧
    r 23 = Tokenizer.word E.position ∧ r 24 = E.closed ∧ r 27 = E.stop := by
  simpa [EvalHold, EvalCall.live] using h

/-- The body of EvalScript is at the instruction `pc`. -/
structure EvalSite (E : EvalCall) (pc : Word) (v : State) : Prop where
  /-- The program counter. -/
  pc : v.pc = pc
  /-- The local variables. -/
  hold : EvalHold E v.regs

/-- A callee returns to the body. -/
theorem EvalHold.back (hold : EvalHold E g) (site : CallSite E.sp g pc v) :
    EvalHold E v.regs := by
  refine hold.keep fun j mem => ?_
  simp only [evalKept, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | mem
  · exact site.top.trans hold.all.1.symm
  · exact site.kept j (by
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [saved])

end BtcLean.Impl.ISA.RV64.CoreEval
