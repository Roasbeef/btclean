import BtcLean.Impl.ISA.RV64.EvalFirstHandler
import BtcLean.Impl.ISA.RV64.BlockWindow

/-!
  # The OP_RETURN and base OP_CHECKSIGADD handlers

  The first branch reports an unconditional failure. The second
  tests the signature version and takes the bad opcode branch for
  a base script.

  Checked claims:
  * OP_RETURN stores optional status 3 and OP_CHECKSIGADD stores
    optional status 15 in base Script.
  * Both paths reach cleanup with false and the alternate stack
    bounds intact. No other memory changes.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.Verify (report)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base : Word}

/-- A direct handler failure loads the empty alternate bounds and
reaches cleanup with false and the indicated status. -/
def FailsDirect (off code : Word) (p : Permissions) (base : Word) (m : Memory) (r : Nat → Word) :=
    Text.Mapped base coreRV64EvalScript m →
    Span p.readable (r 2) 1744 → (r 2).toNat % 8 = 0 →
    readLE m (r 2 + 336) 8 = 0 → readLE m (r 2 + 344) 8 = 0 →
    (r 19 ≠ 0 → DataAccess p.writable (r 19) 4) →
    r 22 = 0 →
    TextAccess p base coreRV64EvalScript.size →
    CheckedArrives p ⟨base + off, r, m⟩ (fun t =>
      t.pc = base + 538 ∧ t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧
      t.regs 8 = 0 ∧ t.regs 26 = 0 ∧ t.regs 25 = 0 ∧ t.mem = report m (r 19) code)

/-- The linked OP_RETURN handler reaches cleanup with false and
optional SCRIPT_ERR_OP_RETURN. -/
theorem opReturn : FailsDirect 5164 3 p base m r := by
  intro mapped access aligned alt last out ver ex
  rv_window mapped ex
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases absent : r 19 = 0
  · rw [ite_eq_right (by simp [absent]), report, ite_eq_left absent]
    rv_window mapped ex
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩
  · rw [ite_eq_left (by simpa using absent), report, ite_eq_right absent]
    rv_window mapped ex
    refine ⟨out absent, ?_⟩
    have now : Text.Mapped base coreRV64EvalScript (storeLE 4 m (r 19) 3) := by
      intro i hi
      exact ((out absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m 3).trans
        (mapped i hi)
    rv_window now ex
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩

/-- The base OP_CHECKSIGADD handler reaches cleanup with false
and optional SCRIPT_ERR_BAD_OPCODE. -/
theorem checkSigAdd : FailsDirect 2572 15 p base m r := by
  intro mapped access aligned alt last out ver ex
  rv_window mapped ex
  rw [ver, ite_eq_right (by decide)]
  rv_window mapped ex
  rv_window mapped ex
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases absent : r 19 = 0
  · rw [ite_eq_left (by simpa using absent), report, ite_eq_left absent]
    rv_window mapped ex
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩
  · rw [ite_eq_right (by simpa using absent), report, ite_eq_right absent]
    rv_window mapped ex
    refine ⟨out absent, ?_⟩
    have now : Text.Mapped base coreRV64EvalScript (storeLE 4 m (r 19) 15) := by
      intro i hi
      exact ((out absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m 15).trans
        (mapped i hi)
    rv_window now ex
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩

end BtcLean.Impl.ISA.RV64.Eval
