import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.X86.Access

/-!
  # The subtraction with borrow in the linked shift masks

  The Go compiler guards a shift by a variable count. It compares the count
  with 64 and subtracts a register from itself with the borrow. The result is
  a mask of ones for a count below 64, and zero otherwise.

  Checked claims:
  * The linked number parser contains both forms.
  * Only register forms decode among the nearby variants.
  * The mask is all ones exactly if the comparison borrowed.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.Btcd.RiscV (Word)

/-- The linked number parser builds the mask twice and inverts a register. -/
theorem sbb_decode :
    decodeAt btcdAMD64MakeScriptNum 307 = some (.sbb 7 7, 3) ∧
    decodeAt btcdAMD64MakeScriptNum 355 = some (.sbb 6 6, 3) ∧
    decodeAt btcdAMD64MakeScriptNum 361 = some (.notReg 0, 3) := by decide +kernel

/-- Memory operands and truncated bytes fail closed. The 32-bit forms decode to
their own instructions. -/
theorem sbb_forms :
    decodeExact [0x48, 0x19, 0xff] = some (.sbb 7 7) ∧
    decodeExact [0x4d, 0x19, 0xc1] = some (.sbb 9 8) ∧
    decodeExact [0x19, 0xff] = some (.sbb32 7 7) ∧
    decodeExact [0x48, 0x19, 0x3f] = none ∧
    decodeExact [0x48, 0x19] = none ∧
    decodeExact [0x48, 0xf7, 0xd0] = some (.notReg 0) ∧
    decodeExact [0xf7, 0xd6] = some (.not32 6) ∧
    decodeExact [0xf7, 0xd0] = some (.not32 0) ∧
    decodeExact [0xf7, 0xd1] = none ∧
    decodeExact [0x48, 0xf7, 0x10] = none := by decide +kernel

/-- A register minus itself with the borrow is a mask. No memory is used, and
the flags are not tracked. -/
theorem sbb_self (p : Permissions) (s : State) (d : Nat) (borrow : Bool)
    (flag : s.flags.test 2 = some borrow) :
    Allowed p s 3 (.sbb d d) ∧
    execute (.sbb d d) 3 s = some { s with
      pc := s.pc + 3
      regs := put s.regs d (if borrow then -1 else 0)
      flags := .unknown } := by
  refine ⟨trivial, ?_⟩
  have ones (x : Word) : x - (x + 1) = -1 := by bv_omega
  simp only [execute, flag, bind, Option.bind, pure]
  cases borrow
  · simp
  · simp only [reduceIte, ones]
    rfl

end BtcLean.Impl.ISA.X86
