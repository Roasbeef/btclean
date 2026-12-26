import BtcLean.Impl.ISA.NumberRules
import BtcLean.Impl.ISA.X86.NumericBinary
import BtcLean.Impl.ISA.X86.NumericOrder
import BtcLean.Impl.ISA.X86.NumericRun
import BtcLean.Impl.ISA.X86.NumericUnary
import BtcLean.Impl.ISA.X86.NumericWithin

/-!
  # btcd's arithmetic and comparison opcodes on x86-64

  Every theorem here is about one opcode function of the pinned btcd binary,
  from its entry to its return. The function returns nil and leaves the stack of
  the Script rule, or it returns an error exactly when the rule fails. That
  includes a short stack and an operand of more than four bytes.

  Checked claims:
  * This holds for the six opcodes with one number, for the twelve opcodes with
    two numbers and for OP_WITHIN.
-/

namespace BtcLean.Impl.ISA.X86.Arithmetic

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Given Job)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Loop (Handles opcodeArgs)
open BtcLean.Impl.ISA.X86.Numeric
open BtcLean.Script.Interpreter (boolNumber)

variable {j : Job} {lib : Library} {d : Nat}

/-- The code of the opcode function is linked, and the loop supplies what the
pops and the push need. The allocator gets `d` bytes of the stack. -/
def Known (j : Job) (lib : Library) (d : Nat) (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ v m, Given j v m → Linked j.p v.I m (base, code) ∧ Needs j.p lib j.H d v.I m

/-- One opcode takes at most this much heap: each pop may build an error, and
the push allocates a slice. -/
def Pays (j : Job) (d n : Nat) : Prop :=
  n * j.H.charge 24 + j.H.charge 9 ≤ j.fee ∧ 256 + d ≤ j.need ∧ 320 ≤ j.need

/-- OP_1ADD from entry to return. -/
theorem oneAdd_runs (known : Known j lib d btcdAMD64Op1AddBase btcdAMD64Op1Add)
    (pays : Pays j d 1) :
    Handles j lib btcdAMD64Op1AddBase opcodeArgs 0x8b :=
  (numbers_run (fun _ _ _ user code => oneAdd_code code user) known (by decide) (by decide)
    (fun _ => numbers_unary (f := (· + 1))) pays.1 pays.2).runs oneAdd_stack

/-- OP_1SUB from entry to return. -/
theorem oneSub_runs (known : Known j lib d btcdAMD64Op1SubBase btcdAMD64Op1Sub)
    (pays : Pays j d 1) :
    Handles j lib btcdAMD64Op1SubBase opcodeArgs 0x8c :=
  (numbers_run (fun _ _ _ user code => oneSub_code code user) known (by decide) (by decide)
    (fun _ => numbers_unary (f := (· - 1))) pays.1 pays.2).runs oneSub_stack

/-- OP_NEGATE from entry to return. -/
theorem negate_runs (known : Known j lib d btcdAMD64OpNegateBase btcdAMD64OpNegate)
    (pays : Pays j d 1) :
    Handles j lib btcdAMD64OpNegateBase opcodeArgs 0x8f :=
  (numbers_run (fun _ _ _ user code => negate_code code user) known (by decide) (by decide)
    (fun _ => numbers_unary (f := (- ·))) pays.1 pays.2).runs negate_stack

/-- OP_ABS from entry to return. -/
theorem abs_runs (known : Known j lib d btcdAMD64OpAbsBase btcdAMD64OpAbs) (pays : Pays j d 1) :
    Handles j lib btcdAMD64OpAbsBase opcodeArgs 0x90 :=
  (numbers_run (fun _ _ _ user code => abs_code code user) known (by decide) (by decide)
    (fun _ => numbers_unary (f := (fun n => |n|))) pays.1 pays.2).runs abs_stack

/-- OP_NOT from entry to return. -/
theorem not_runs (known : Known j lib d btcdAMD64OpNotBase btcdAMD64OpNot) (pays : Pays j d 1) :
    Handles j lib btcdAMD64OpNotBase opcodeArgs 0x91 :=
  (numbers_run (fun _ _ _ user code => not_code code user) known (by decide) (by decide)
    (fun _ => numbers_unary (f := fun n => boolNumber (n = 0))) pays.1 pays.2).runs not_stack

/-- OP_0NOTEQUAL from entry to return. -/
theorem notEqual_runs (known : Known j lib d btcdAMD64Op0NotEqualBase btcdAMD64Op0NotEqual)
    (pays : Pays j d 1) :
    Handles j lib btcdAMD64Op0NotEqualBase opcodeArgs 0x92 :=
  (numbers_run (fun _ _ _ user code => notEqual_code code user) known (by decide) (by decide)
    (fun _ => numbers_unary (f := fun n => boolNumber (n ≠ 0))) pays.1 pays.2).runs notEqual_stack

/-- OP_ADD from entry to return. -/
theorem add_runs (known : Known j lib d btcdAMD64OpAddBase btcdAMD64OpAdd) (pays : Pays j d 2) :
    Handles j lib btcdAMD64OpAddBase opcodeArgs 0x93 :=
  (numbers_run (fun _ _ _ user code => add_code code user) known (by decide) (by decide)
    (fun _ => numbers_binary (g := (· + ·))) pays.1 pays.2).runs add_stack

/-- OP_SUB from entry to return. -/
theorem sub_runs (known : Known j lib d btcdAMD64OpSubBase btcdAMD64OpSub) (pays : Pays j d 2) :
    Handles j lib btcdAMD64OpSubBase opcodeArgs 0x94 :=
  (numbers_run (fun _ _ _ user code => sub_code code user) known (by decide) (by decide)
    (fun _ => numbers_binary (g := (· - ·))) pays.1 pays.2).runs sub_stack

/-- OP_BOOLAND from entry to return. -/
theorem boolAnd_runs (known : Known j lib d btcdAMD64OpBoolAndBase btcdAMD64OpBoolAnd)
    (pays : Pays j d 2) :
    Handles j lib btcdAMD64OpBoolAndBase opcodeArgs 0x9a :=
  (numbers_run (fun _ _ _ user code => boolAnd_code code user) known (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a ≠ 0 ∧ b ≠ 0)))
    pays.1 pays.2).runs boolAnd_stack

/-- OP_BOOLOR from entry to return. -/
theorem boolOr_runs (known : Known j lib d btcdAMD64OpBoolOrBase btcdAMD64OpBoolOr)
    (pays : Pays j d 2) :
    Handles j lib btcdAMD64OpBoolOrBase opcodeArgs 0x9b :=
  (numbers_run (fun _ _ _ user code => boolOr_code code user) known (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a ≠ 0 ∨ b ≠ 0)))
    pays.1 pays.2).runs boolOr_stack

/-- OP_NUMEQUAL from entry to return. -/
theorem numEqual_runs (known : Known j lib d btcdAMD64OpNumEqualBase btcdAMD64OpNumEqual)
    (pays : Pays j d 2) :
    Handles j lib btcdAMD64OpNumEqualBase opcodeArgs 0x9c :=
  (numbers_run (fun _ _ _ user code => numEqual_code code user) known (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a = b)))
    pays.1 pays.2).runs numEqual_stack

/-- OP_NUMNOTEQUAL from entry to return. -/
theorem numNotEqual_runs (known : Known j lib d btcdAMD64OpNumNotEqualBase btcdAMD64OpNumNotEqual)
    (pays : Pays j d 2) :
    Handles j lib btcdAMD64OpNumNotEqualBase opcodeArgs 0x9e :=
  (numbers_run (fun _ _ _ user code => numNotEqual_code code user) known (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a ≠ b)))
    pays.1 pays.2).runs numNotEqual_stack

/-- OP_LESSTHAN from entry to return. -/
theorem lessThan_runs (known : Known j lib d btcdAMD64OpLessThanBase btcdAMD64OpLessThan)
    (pays : Pays j d 2) :
    Handles j lib btcdAMD64OpLessThanBase opcodeArgs 0x9f :=
  (numbers_run (fun _ _ _ user code => lessThan_code code user) known (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a < b)))
    pays.1 pays.2).runs lessThan_stack

/-- OP_GREATERTHAN from entry to return. -/
theorem greaterThan_runs (known : Known j lib d btcdAMD64OpGreaterThanBase btcdAMD64OpGreaterThan)
    (pays : Pays j d 2) :
    Handles j lib btcdAMD64OpGreaterThanBase opcodeArgs 0xa0 :=
  (numbers_run (fun _ _ _ user code => greaterThan_code code user) known (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a > b)))
    pays.1 pays.2).runs greaterThan_stack

/-- OP_LESSTHANOREQUAL from entry to return. -/
theorem lessThanOrEqual_runs
    (known : Known j lib d btcdAMD64OpLessThanOrEqualBase btcdAMD64OpLessThanOrEqual)
    (pays : Pays j d 2) :
    Handles j lib btcdAMD64OpLessThanOrEqualBase opcodeArgs 0xa1 :=
  (numbers_run (fun _ _ _ user code => lessThanOrEqual_code code user) known (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a ≤ b)))
    pays.1 pays.2).runs lessThanOrEqual_stack

/-- OP_GREATERTHANOREQUAL from entry to return. -/
theorem greaterThanOrEqual_runs
    (known : Known j lib d btcdAMD64OpGreaterThanOrEqualBase btcdAMD64OpGreaterThanOrEqual)
    (pays : Pays j d 2) :
    Handles j lib btcdAMD64OpGreaterThanOrEqualBase opcodeArgs 0xa2 :=
  (numbers_run (fun _ _ _ user code => greaterThanOrEqual_code code user) known
    (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a ≥ b)))
    pays.1 pays.2).runs greaterThanOrEqual_stack

/-- OP_MIN from entry to return. -/
theorem min_runs (known : Known j lib d btcdAMD64OpMinBase btcdAMD64OpMin) (pays : Pays j d 2) :
    Handles j lib btcdAMD64OpMinBase opcodeArgs 0xa3 :=
  (numbers_run (fun _ _ _ user code => min_code code user) known (by decide) (by decide)
    (fun _ => numbers_binary (g := (fun a b => if a < b then a else b)))
    pays.1 pays.2).runs min_stack

/-- OP_MAX from entry to return. -/
theorem max_runs (known : Known j lib d btcdAMD64OpMaxBase btcdAMD64OpMax) (pays : Pays j d 2) :
    Handles j lib btcdAMD64OpMaxBase opcodeArgs 0xa4 :=
  (numbers_run (fun _ _ _ user code => max_code code user) known (by decide) (by decide)
    (fun _ => numbers_binary (g := (fun a b => if a > b then a else b)))
    pays.1 pays.2).runs max_stack

/-- OP_WITHIN from entry to return. -/
theorem within_runs (known : Known j lib d btcdAMD64OpWithinBase btcdAMD64OpWithin)
    (pays : Pays j d 3) :
    Handles j lib btcdAMD64OpWithinBase opcodeArgs 0xa5 :=
  (numbers_run (fun _ _ _ user code => within_code code user) known (by decide) (by decide)
    (fun _ => numbers_within) pays.1 pays.2).runs within_onStack

end BtcLean.Impl.ISA.X86.Arithmetic
