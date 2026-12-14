import BtcLean.Impl.ISA.RV64.EvalFirstHandler
import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.Spend.Underflow

/-!
  # Empty stack errors in the linked RV64 interpreter

  The stack vector is empty when its two end pointers agree. Some
  handlers compare them directly. Others compare the byte distance
  against a minimum size. The same proof follows both branches and
  checks the load of the depth multiplier wherever it occurs.

  Checked claims:
  * Each of the 48 first bytes selects one of 24 linked handlers.
  * All 24 handlers take the empty stack branch, load the alternate
    stack bounds and report status 17 when requested.
  * No other memory changes before cleanup.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.Verify (report)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base : Word}

/-- The empty main stack branch reaches cleanup with false and optional
status 17. The only write is to the status pointer, if present. -/
def Underflow (off : Word) (p : Permissions) (base : Word) (m : Memory) (r : Nat → Word) :=
    Text.Mapped base coreRV64EvalScript m →
    Span p.readable (r 2) 1744 → (r 2).toNat % 8 = 0 →
    readLE m (r 2 + 336) 8 = 0 → readLE m (r 2 + 344) 8 = 0 →
    (r 19 ≠ 0 → DataAccess p.writable (r 19) 4) →
    Span p.readable (r 9) 24 → (r 9).toNat % 8 = 0 →
    readLE m (r 9 + 8) 8 = readLE m (r 9) 8 →
    DataAccess p.readable (base + 0x2ab478#64) 8 →
    TextAccess p base coreRV64EvalScript.size →
    CheckedArrives p ⟨base + off, r, m⟩ (fun t =>
      t.pc = base + 538 ∧ t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧
      t.regs 8 = 0 ∧ t.regs 26 = 0 ∧ t.regs 25 = 0 ∧ t.mem = report m (r 19) 17)

local macro "check_stack " p:ident base:ident m:ident r:ident : tactic =>
  `(tactic| (
    intro mapped access aligned alt last out stack sa empty read ex
    have stk : DataAccess ($p).readable ($r 9) 8 := ⟨sa, by simpa using stack.field 0 8 (by decide)⟩
    have hi : DataAccess ($p).readable ($r 9 + 8) 8 :=
      Spend.rvSlot stack sa (by decide) (by decide) (by decide)
    rv_window mapped ex
    first
    | refine ⟨stk, hi, read, ?_⟩
    | refine ⟨hi, stk, read, ?_⟩
    | refine ⟨hi, stk, ?_⟩
    | refine ⟨stk, hi, ?_⟩
    simp (config := { decide := true }) only [empty, BitVec.sub_self, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    rv_window mapped ex
    rv_window mapped ex
    refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
      Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
    by_cases absent : $r 19 = 0
    · rw [ite_eq_left (by simpa using absent), report, ite_eq_left absent]
      rv_window mapped ex
      exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩
    · rw [ite_eq_right (by simpa using absent), report, ite_eq_right absent]
      rv_window mapped ex
      refine ⟨out absent, ?_⟩
      have now : Text.Mapped $base coreRV64EvalScript (storeLE 4 $m ($r 19) 17) := by
        intro i hi
        exact ((out absent).2.store_outside (($p).protectedCode _ (ex.2.2 i hi)) $m 17).trans
          (mapped i hi)
      rv_window now ex
      exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩))

-- Keep only one handler proof in elaboration at a time. Each one
-- checks several windows of the same large linked symbol.
set_option Elab.async false

private theorem emptyVerifyTop : Underflow 4282 p base m r := by
  check_stack p base m r

private theorem emptyToAltStack : Underflow 4960 p base m r := by
  check_stack p base m r

private theorem emptyTwoDrop : Underflow 3040 p base m r := by
  check_stack p base m r

private theorem emptyTwoDup : Underflow 4226 p base m r := by
  check_stack p base m r

private theorem emptyThreeDup : Underflow 4168 p base m r := by
  check_stack p base m r

private theorem emptyTwoOver : Underflow 4902 p base m r := by
  check_stack p base m r

private theorem emptyTwoRot : Underflow 4110 p base m r := by
  check_stack p base m r

private theorem emptyTwoSwap : Underflow 2920 p base m r := by
  check_stack p base m r

private theorem emptyIfDup : Underflow 2708 p base m r := by
  check_stack p base m r

private theorem emptyDrop : Underflow 2640 p base m r := by
  check_stack p base m r

private theorem emptyDup : Underflow 4600 p base m r := by
  check_stack p base m r

private theorem emptyNip : Underflow 4464 p base m r := by
  check_stack p base m r

private theorem emptyOver : Underflow 4786 p base m r := by
  check_stack p base m r

private theorem emptyPickOrRoll : Underflow 2350 p base m r := by
  check_stack p base m r

private theorem emptyRot : Underflow 3960 p base m r := by
  check_stack p base m r

private theorem emptySwap : Underflow 3904 p base m r := by
  check_stack p base m r

private theorem emptyTuck : Underflow 3512 p base m r := by
  check_stack p base m r

private theorem emptySize : Underflow 3438 p base m r := by
  check_stack p base m r

private theorem emptyEqual : Underflow 1994 p base m r := by
  check_stack p base m r

private theorem emptyUnary : Underflow 1554 p base m r := by
  check_stack p base m r

private theorem emptyBinary : Underflow 1460 p base m r := by
  check_stack p base m r

private theorem emptyWithin : Underflow 2978 p base m r := by
  check_stack p base m r

private theorem emptyHashTop : Underflow 1630 p base m r := by
  check_stack p base m r

private theorem emptyCheckSig : Underflow 2240 p base m r := by
  check_stack p base m r

private def stackOffsets : List Word :=
  [4282, 4960, 3040, 4226, 4168, 4902, 4110, 2920, 2708, 2640, 4600, 4464,
    4786, 2350, 3960, 3904, 3512, 3438, 1994, 1554, 1460, 2978, 1630, 2240]

/-- Every listed opcode selects a handler that reports status 17 on
an empty main stack and reaches cleanup with a false result. -/
theorem underflow {op : UInt8} (bad : op ∈ Spend.stackUsers) :
    Underflow (opcodeOffset op 0) p base m r := by
  have all : Spend.stackUsers.all (fun i => decide (opcodeOffset i 0 ∈ stackOffsets)) = true := by
    decide +kernel
  have member : opcodeOffset op 0 ∈ stackOffsets :=
    of_decide_eq_true (List.all_eq_true.mp all op bad)
  have routes : ∀ off ∈ stackOffsets, Underflow off p base m r := by
    simp only [stackOffsets, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨emptyVerifyTop, emptyToAltStack, emptyTwoDrop, emptyTwoDup, emptyThreeDup,
      emptyTwoOver, emptyTwoRot, emptyTwoSwap, emptyIfDup, emptyDrop,
      emptyDup, emptyNip, emptyOver, emptyPickOrRoll, emptyRot,
      emptySwap, emptyTuck, emptySize, emptyEqual, emptyUnary,
      emptyBinary, emptyWithin, emptyHashTop, emptyCheckSig⟩
  exact routes _ member

end BtcLean.Impl.ISA.RV64.Eval
