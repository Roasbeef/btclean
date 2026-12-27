import BtcLean.Impl.ISA.X86.Access

/-!
  # Preserving the x86-64 thread base across calls and returns

  Checked claims:
  * Every supported instruction preserves the FS base.
  * Checked traces and returns preserve the same base.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {s t : State} {p : Permissions}

private theorem writeBase {w : Bool} {d : Operand} {v : Word}
    (eq : write s w d v = some t) : t.fsBase = s.fsBase := by
  cases d <;> simp only [write, Option.some.injEq] at eq
  all_goals first | contradiction | subst t; rfl

/-- No supported instruction changes the caller's thread-local base. -/
theorem execute_fsBase {op : Instruction} {n : Nat} (done : execute op n s = some t) :
    t.fsBase = s.fsBase := by
  cases op
  case mov | add | sub | xor | band | neg | inc | dec | shl | shr | sar =>
    simp only [execute] at done
    have kept := writeBase done
    exact kept
  case setcc cc d =>
    cases bit : s.flags.test cc <;> cases d <;>
      simp only [execute, bit, Option.some.injEq] at done
    all_goals first | contradiction | subst t; rfl
  case movups a _ | movaps a _ | storeWord a _ | storeByte a _ | storeImmByte a _
      | jmpMem a | cmpWord a _ | movdqu _ a | movzx _ _ a | lea _ _ a | testMask a _
      | storeImmWord a _ | movqStore a _ | movhps a _ | lockByte _ a _ | addImmByte a _
      | borStore _ a _ =>
    cases a <;> simp only [execute, write, Option.some.injEq] at done
    all_goals first | contradiction | subst t | (split at done <;> cases done)
    all_goals rfl
  all_goals
    simp only [execute, write, bind, Option.bind, pure] at done
    repeat' (split at done <;> simp only [Option.some.injEq, reduceCtorEq] at done)
    all_goals first | contradiction | cases done
    all_goals rfl

/-- A checked trace keeps the incoming FS base. -/
theorem CheckedTrace.fsBase (path : CheckedTrace p s t) : t.fsBase = s.fsBase := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨_, _, _, _, _, _, run, _⟩ := step
    exact (execute_fsBase run).trans ih

/-- A checked return keeps the incoming FS base. -/
theorem Returns.fsBase (path : Returns p s (· = t)) : t.fsBase = s.fsBase := by
  obtain ⟨_, _, before, _, ret, rfl⟩ := path
  exact CheckedTrace.fsBase (before.tail ret)

end BtcLean.Impl.ISA.X86
