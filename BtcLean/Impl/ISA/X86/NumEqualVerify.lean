import BtcLean.Impl.ISA.X86.Arithmetic
import BtcLean.Impl.ISA.X86.LoopThenVerify

/-!
  # btcd's OP_NUMEQUALVERIFY on x86-64

  The function calls the function for OP_NUMEQUAL and then abstractVerify. The
  heap budget of the opcode covers both calls.

  Checked claims:
  * From its entry to its return the function does what the Script rule says.
    That includes a short stack, an operand of more than four bytes and two
    numbers that are not equal.
-/

namespace BtcLean.Impl.ISA.X86.Arithmetic

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.Numeric
open BtcLean.Script.Interpreter (boolNumber)

variable {j : Job} {lib : Library} {d one two : Nat}

/-- OP_NUMEQUALVERIFY from entry to return. -/
theorem numEqualVerify_runs (split : one + two ≤ j.fee)
    (known : ∀ I m, j.extra I m →
      Linked j.p I m (btcdAMD64OpNumEqualVerifyBase, btcdAMD64OpNumEqualVerify))
    (equal : Known (j.paying one) lib d btcdAMD64OpNumEqualBase btcdAMD64OpNumEqual)
    (pays : Pays (j.paying one) d 2)
    (code : ∀ (v : Visit) m, j.extra v.I m → VerifyNeeds j.p lib j.H d v.I m)
    (named : ∀ (v : Visit) m, j.extra v.I m → Named j.p v.I m (record btcdAMD64OpcodesBase 0x9d))
    (fee : ∀ (v : Visit) m, j.extra v.I m → j.H.charge ((readLE m
      (record btcdAMD64OpcodesBase 0x9d + 16) 8).toNat + 7) + j.H.charge 24 ≤ two) :
    Handles (j.under 56) lib btcdAMD64OpNumEqualVerifyBase opcodeArgs 0x9d :=
  (thenVerify_run numEqualVerify_code known split
    (numbers_run (fun _ _ _ user code => numEqual_code code user) equal (by decide) (by decide)
      (fun _ => numbers_binary (g := fun a b => boolNumber (a = b))) pays.1 pays.2)
    (verify_stack (j := j.paying two) code named pays.2 fee) binary_shorter).runs
    numEqualVerify_stack

end BtcLean.Impl.ISA.X86.Arithmetic
