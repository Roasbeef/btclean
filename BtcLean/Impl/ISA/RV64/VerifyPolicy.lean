import BtcLean.Impl.ISA.RV64.VerifyGuard

/-!
  # The consensus entry to RV64 VerifyScript

  With SIGPUSHONLY off, the witness selection leads directly to
  initialization of the two work stacks. A supplied error slot receives
  the initial unknown error code before any interpreter call.

  Checked claims:
  * The policy check falls through to stack initialization.
  * The only additional write is the optional error slot.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard : Word}

/-- Set the requested error code when the caller passes an error slot. -/
def report (m : Memory) (err code : Word) : Memory :=
  if err = 0 then m else storeLE 4 m err code

private theorem consensus (mapped : Text.Mapped base part m)
    (live : Live r sp guard regs) (off : r 13 &&& 32 = 0)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 116, regs, m⟩ (fun t =>
      t.pc = base + 134 ∧ t.regs 18 = regs 18 ∧ Live r sp guard t.regs ∧ t.mem = m) := by
  rv_block mapped
  rw [live.2.2.2.2.1, off, ite_eq_left (by decide)]
  refine ⟨_, .refl, rfl, rfl, ?_, rfl⟩
  simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live

/-- With the policy-only push check off, either error pointer choice
reaches stack initialization with the original arguments preserved. -/
theorem policyOff (mapped : Text.Mapped base part m)
    (live : Live r sp guard regs) (off : r 13 &&& 32 = 0)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 110, regs, m⟩ (fun t =>
      t.pc = base + 134 ∧ t.regs 18 = regs 18 ∧ Live r sp guard t.regs ∧
      t.mem = report m (r 15) 1) := by
  rv_block mapped
  rw [live.2.2.2.1]
  by_cases absent : r 15 = 0
  · rw [ite_eq_left (by simpa using absent)]
    simp only [report, ite_eq_left absent]
    exact consensus mapped live off ex
  rw [ite_eq_right (by simpa using absent)]
  rv_block mapped
  rw [live.2.2.2.1]
  refine ⟨status absent, ?_⟩
  have now : Text.Mapped base part (storeLE 4 m (r 15) 1) := by
    intro i hi
    have safe := p.protectedCode _ (ex.2.2 i hi)
    exact ((status absent).2.store_outside safe m 1).trans (mapped i hi)
  simp only [report, ite_eq_right absent]
  apply consensus now _ off ex
  simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live

end BtcLean.Impl.ISA.RV64.Verify
