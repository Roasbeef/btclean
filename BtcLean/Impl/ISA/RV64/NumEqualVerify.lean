import BtcLean.Impl.ISA.RV64.Arithmetic
import BtcLean.Impl.ISA.RV64.LoopThenVerify
import BtcLean.Impl.ISA.RV64.VerifyStack

/-!
  # btcd's OP_NUMEQUALVERIFY on RV64

  The function calls the function for OP_NUMEQUAL and then abstractVerify. The
  heap budget of the opcode covers both calls.

  Checked claims:
  * From its entry to its return the function does what the Script rule says.
    That includes a short stack, an operand of more than four bytes and two
    numbers that are not equal.
-/

namespace BtcLean.Impl.ISA.RV64.Arithmetic

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground numbers_binary)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script.Interpreter (boolNumber)

variable {j : Job} {lib : Library} {one two : Nat}

/-- OP_NUMEQUALVERIFY from entry to return. -/
theorem numEqualVerify_runs (split : one + two ≤ j.fee)
    (known : ∀ I m, j.extra I m →
      Linked j.p I m (btcdRV64OpNumEqualVerifyBase, btcdRV64OpNumEqualVerify))
    (equal : Known (j.pay one) lib btcdRV64OpNumEqualBase btcdRV64OpNumEqual)
    (pays : Pays (j.pay one) 2)
    (link : ∀ v m, j.extra v.I m → VerifyBoolCode (ground j v m) lib) (deep : 232 ≤ j.need)
    (price : ∀ n ≤ 29, j.H.charge 24 + j.H.charge n + j.H.charge 24 ≤ two) :
    Runs (j.under 48) lib btcdRV64OpNumEqualVerifyBase opcodeArgs 0x9d :=
  (thenVerify_run numEqualVerify_code known split
    (numbers_run numEqual_code equal.needs (by decide) (by decide)
      (fun _ => numbers_binary (g := fun a b => boolNumber (a = b))) pays.1 pays.2)
    (verify_stack (j := j.pay two) link deep price) binary_shorter).runs numEqualVerify_stack

end BtcLean.Impl.ISA.RV64.Arithmetic
