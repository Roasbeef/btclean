import BtcLean.Impl.ISA.RV64.CoreCheckerCall
import BtcLean.Impl.ISA.X86.EvalConsensusMask

/-!
  # The arguments of Core's EvalChecksig on RV64

  EvalChecksig keeps its arguments in callee-saved registers until it
  returns. The registers of its caller lie on the stack.

  Checked claims:
  * Calls that restore the callee-saved registers keep all arguments.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages
open CoreSha (saved)

/-- The linked address of EvalChecksig. -/
abbrev helperEntry : Word := coreRV64EvalCheckSigBase

/-- One call of EvalChecksig. -/
structure HelperCall where
  /-- The stack pointer after the prologue. -/
  sp : Word
  /-- The signature vector. -/
  sig : Word
  /-- The key vector. -/
  key : Word
  /-- The signature checker. -/
  checker : Word
  /-- The status word. -/
  err : Word
  /-- The result byte. -/
  out : Word
  /-- The address of the stack guard. -/
  cell : Word
  /-- The return address. -/
  back : Word
  /-- The script flags. -/
  flags : Script.Flags
  /-- The signature version. -/
  version : Script.SigVersion
  /-- The registers of the caller. -/
  g : Nat → Word

/-- The words that the epilogue reads. -/
def helperSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(120, guard), (136, g 27), (144, g 26), (152, g 25), (160, g 24), (168, g 23), (176, g 22),
    (184, g 21), (192, g 20), (200, g 19), (208, g 18), (216, g 9), (224, g 8), (232, back)]

variable {E : HelperCall} {r t : Nat → Word}

/-- The registers that hold arguments between two calls. -/
def HelperCall.live (E : HelperCall) : List (Nat × Word) :=
  [(2, E.sp), (3, E.g 3), (4, E.g 4), (8, versionWord E.version),
    (9, X86.Eval.Consensus.argument E.flags), (18, E.sig), (19, E.key), (20, E.cell),
    (21, E.err), (22, E.out), (23, E.checker)]

/-- The registers hold the arguments. -/
def HelperHold (E : HelperCall) (r : Nat → Word) : Prop := ∀ v ∈ E.live, r v.1 = v.2

/-- They do so as long as the callee-saved registers are the same. -/
theorem HelperHold.same (h : HelperHold E r) (same : ∀ j ∈ 2 :: saved, t j = r j) :
    HelperHold E t := fun v mem => by
  refine (same v.1 ?_).trans (h v mem)
  simp only [HelperCall.live, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [saved]

/-- The registers that hold the arguments. -/
def helperKept : List Nat := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23]

/-- The arguments stay if these registers are the same. -/
theorem HelperHold.keep (h : HelperHold E r) (same : ∀ j ∈ helperKept, t j = r j) :
    HelperHold E t := fun v mem => by
  refine (same v.1 ?_).trans (h v mem)
  simp only [HelperCall.live, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [helperKept]

/-- The arguments one by one. -/
theorem HelperHold.all (h : HelperHold E r) : r 2 = E.sp ∧ r 3 = E.g 3 ∧ r 4 = E.g 4 ∧
    r 8 = versionWord E.version ∧ r 9 = X86.Eval.Consensus.argument E.flags ∧ r 18 = E.sig ∧
    r 19 = E.key ∧ r 20 = E.cell ∧ r 21 = E.err ∧ r 22 = E.out ∧ r 23 = E.checker := by
  simpa [HelperHold, HelperCall.live] using h

end BtcLean.Impl.ISA.RV64.CoreSpend
