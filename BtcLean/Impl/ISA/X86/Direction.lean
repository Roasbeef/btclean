import BtcLean.Impl.ISA.X86.Access
import BtcLean.Impl.ISA.X86.RegisterBounds

/-!
  # The x86-64 direction flag across checked instructions

  General registers occupy slots 0 through 15, and the XMM halves
  occupy slots 16 through 47. The direction flag lives in slot 48.
  None of the supported decoded instructions writes this slot.

  Checked claims:
  * Execution with a bounded destination preserves slot 48.
  * Every checked path preserves the incoming direction flag.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {s t : State} {p : Permissions}

private theorem writeSlot {w : Bool} {d : Operand} {v : Word}
    (bound : d.Bounded) (eq : write s w d v = some t) : t.regs dfSlot = s.regs dfSlot := by
  cases d <;> simp only [write, Operand.Bounded, Option.some.injEq] at eq bound
  all_goals first | contradiction | subst t
  all_goals first | rfl | simp (disch := omega) only [put_apply, dfSlot, ite_eq_right]

/-- An instruction with an in-range register destination leaves the
direction slot untouched, including when the destination is XMM15. -/
theorem execute_slot {op : Instruction} {n : Nat}
    (bound : op.Bounded) (done : execute op n s = some t) :
    t.regs dfSlot = s.regs dfSlot := by
  cases op <;> simp only [Instruction.Bounded] at bound
  case mov | add | sub | xor | band | neg | inc | dec | shl | shr | sar =>
    simp only [execute] at done
    have kept := writeSlot bound done
    exact kept
  case setcc cc d =>
    cases bit : s.flags.test cc <;> cases d <;>
      simp only [execute, bit, Option.some.injEq, Operand.Bounded] at done bound
    all_goals first | contradiction | subst t
    all_goals first | rfl | simp (disch := omega) only [put_apply, dfSlot, ite_eq_right]
  case movups a _ | movaps a _ | movqStore a _ | movhps a _ | storeWord a _ | storeByte a _
      | lockByte _ a _ | addImmByte a _ | borStore _ a _
      | storeImmByte a _ | storeImmWord a _ | jmpMem a | cmpWord a _ | movdqu _ a
      | movzx _ _ a | lea _ _ a | testMask a _ =>
    cases a <;> simp only [execute, write, Option.some.injEq] at done
    all_goals first | contradiction | subst t | (split at done <;> cases done)
    all_goals first | rfl | simp (disch := omega) only [put_apply, dfSlot, ite_eq_right]
  all_goals
    simp only [execute, write, bind, Option.bind, pure] at done
    repeat' (split at done <;> simp only [Option.some.injEq, reduceCtorEq] at done)
    all_goals first | contradiction | cases done
    all_goals first | rfl | simp (disch := omega) only [put_apply, dfSlot, ite_eq_right]

/-- The incremental decoder and all checked machine effects preserve
the direction flag throughout a trace. -/
theorem CheckedTrace.direction (path : CheckedTrace p s t) :
    t.directionFlag = s.directionFlag := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨_, _, dec, _, _, _, run, _⟩ := step
    exact (congrArg (fun r : Word => r.getLsbD 0)
      (execute_slot (firstDecode_bounded dec) run)).trans ih

end BtcLean.Impl.ISA.X86
