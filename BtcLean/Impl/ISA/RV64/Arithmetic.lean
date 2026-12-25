import BtcLean.Impl.ISA.NumberRules
import BtcLean.Impl.ISA.RV64.BinaryCode
import BtcLean.Impl.ISA.RV64.CompareCode
import BtcLean.Impl.ISA.RV64.LoopLeaf
import BtcLean.Impl.ISA.RV64.NumberLinks
import BtcLean.Impl.ISA.RV64.OrderCode
import BtcLean.Impl.ISA.RV64.UnaryCode
import BtcLean.Impl.ISA.RV64.WithinCode

/-!
  # btcd's arithmetic and comparison opcodes on RV64

  Every theorem here is about one opcode function of the pinned btcd binary,
  from its entry to its return. The function returns nil and leaves the stack of
  the Script rule, or it returns an error exactly when the rule fails. That
  includes a short stack and an operand of more than four bytes.

  Checked claims:
  * This holds for the six opcodes with one number, for the twelve opcodes with
    two numbers and for OP_WITHIN.
-/

namespace BtcLean.Impl.ISA.RV64.Arithmetic

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Given Job)
open BtcLean.Impl.ISA.RV64.Loop (Runs opcodeArgs)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script.Interpreter (boolNumber)

variable {j : Job} {lib : Library}

/-- The code of the opcode function is linked, and the loop supplies what the
pops and the push need. -/
def Known (j : Job) (lib : Library) (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ v m, Given j v m → Linked j.p v.I m (base, code) ∧ NumberLinks (ground j v m) lib

/-- That is enough for the proof of the opcode function. -/
theorem Known.needs {base : Word} {code : Array (BitVec 8)} (h : Known j lib base code) :
    ∀ v m, Given j v m → Linked j.p v.I m (base, code) ∧ NumberNeeds (ground j v m) lib :=
  fun v m given => ⟨(h v m given).1, (h v m given).2.needs given⟩

/-- One opcode takes at most this much heap: each pop may build an error, and
the push allocates a slice. -/
def Pays (j : Job) (n : Nat) : Prop :=
  n * j.H.charge 24 + j.H.charge 9 ≤ j.fee ∧ 232 ≤ j.need

/-- OP_1ADD from entry to return. -/
theorem oneAdd_runs (known : Known j lib btcdRV64Op1AddBase btcdRV64Op1Add) (pays : Pays j 1) :
    Runs j lib btcdRV64Op1AddBase opcodeArgs 0x8b :=
  (numbers_run oneAdd_code known.needs (by decide) (by decide)
    (fun _ => numbers_unary (f := (· + 1))) pays.1 pays.2).runs oneAdd_stack

/-- OP_1SUB from entry to return. -/
theorem oneSub_runs (known : Known j lib btcdRV64Op1SubBase btcdRV64Op1Sub) (pays : Pays j 1) :
    Runs j lib btcdRV64Op1SubBase opcodeArgs 0x8c :=
  (numbers_run oneSub_code known.needs (by decide) (by decide)
    (fun _ => numbers_unary (f := (· - 1))) pays.1 pays.2).runs oneSub_stack

/-- OP_NEGATE from entry to return. -/
theorem negate_runs (known : Known j lib btcdRV64OpNegateBase btcdRV64OpNegate) (pays : Pays j 1) :
    Runs j lib btcdRV64OpNegateBase opcodeArgs 0x8f :=
  (numbers_run negate_code known.needs (by decide) (by decide)
    (fun _ => numbers_unary (f := (- ·))) pays.1 pays.2).runs negate_stack

/-- OP_ABS from entry to return. -/
theorem abs_runs (known : Known j lib btcdRV64OpAbsBase btcdRV64OpAbs) (pays : Pays j 1) :
    Runs j lib btcdRV64OpAbsBase opcodeArgs 0x90 :=
  (numbers_run abs_code known.needs (by decide) (by decide)
    (fun _ => numbers_unary (f := (fun n => |n|))) pays.1 pays.2).runs abs_stack

/-- OP_NOT from entry to return. -/
theorem not_runs (known : Known j lib btcdRV64OpNotBase btcdRV64OpNot) (pays : Pays j 1) :
    Runs j lib btcdRV64OpNotBase opcodeArgs 0x91 :=
  (numbers_run not_code known.needs (by decide) (by decide)
    (fun _ => numbers_unary (f := fun n => boolNumber (n = 0))) pays.1 pays.2).runs not_stack

/-- OP_0NOTEQUAL from entry to return. -/
theorem notEqual_runs (known : Known j lib btcdRV64Op0NotEqualBase btcdRV64Op0NotEqual)
    (pays : Pays j 1) :
    Runs j lib btcdRV64Op0NotEqualBase opcodeArgs 0x92 :=
  (numbers_run notEqual_code known.needs (by decide) (by decide)
    (fun _ => numbers_unary (f := fun n => boolNumber (n ≠ 0))) pays.1 pays.2).runs notEqual_stack

/-- OP_ADD from entry to return. -/
theorem add_runs (known : Known j lib btcdRV64OpAddBase btcdRV64OpAdd) (pays : Pays j 2) :
    Runs j lib btcdRV64OpAddBase opcodeArgs 0x93 :=
  (numbers_run add_code known.needs (by decide) (by decide)
    (fun _ => numbers_binary (g := (· + ·))) pays.1 pays.2).runs add_stack

/-- OP_SUB from entry to return. -/
theorem sub_runs (known : Known j lib btcdRV64OpSubBase btcdRV64OpSub) (pays : Pays j 2) :
    Runs j lib btcdRV64OpSubBase opcodeArgs 0x94 :=
  (numbers_run sub_code known.needs (by decide) (by decide)
    (fun _ => numbers_binary (g := (· - ·))) pays.1 pays.2).runs sub_stack

/-- OP_BOOLAND from entry to return. -/
theorem boolAnd_runs (known : Known j lib btcdRV64OpBoolAndBase btcdRV64OpBoolAnd)
    (pays : Pays j 2) :
    Runs j lib btcdRV64OpBoolAndBase opcodeArgs 0x9a :=
  (numbers_run boolAnd_code known.needs (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a ≠ 0 ∧ b ≠ 0)))
    pays.1 pays.2).runs boolAnd_stack

/-- OP_BOOLOR from entry to return. -/
theorem boolOr_runs (known : Known j lib btcdRV64OpBoolOrBase btcdRV64OpBoolOr) (pays : Pays j 2) :
    Runs j lib btcdRV64OpBoolOrBase opcodeArgs 0x9b :=
  (numbers_run boolOr_code known.needs (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a ≠ 0 ∨ b ≠ 0)))
    pays.1 pays.2).runs boolOr_stack

/-- OP_NUMEQUAL from entry to return. -/
theorem numEqual_runs (known : Known j lib btcdRV64OpNumEqualBase btcdRV64OpNumEqual)
    (pays : Pays j 2) :
    Runs j lib btcdRV64OpNumEqualBase opcodeArgs 0x9c :=
  (numbers_run numEqual_code known.needs (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a = b)))
    pays.1 pays.2).runs numEqual_stack

/-- OP_NUMNOTEQUAL from entry to return. -/
theorem numNotEqual_runs (known : Known j lib btcdRV64OpNumNotEqualBase btcdRV64OpNumNotEqual)
    (pays : Pays j 2) :
    Runs j lib btcdRV64OpNumNotEqualBase opcodeArgs 0x9e :=
  (numbers_run numNotEqual_code known.needs (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a ≠ b)))
    pays.1 pays.2).runs numNotEqual_stack

/-- OP_LESSTHAN from entry to return. -/
theorem lessThan_runs (known : Known j lib btcdRV64OpLessThanBase btcdRV64OpLessThan)
    (pays : Pays j 2) :
    Runs j lib btcdRV64OpLessThanBase opcodeArgs 0x9f :=
  (numbers_run lessThan_code known.needs (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a < b)))
    pays.1 pays.2).runs lessThan_stack

/-- OP_GREATERTHAN from entry to return. -/
theorem greaterThan_runs (known : Known j lib btcdRV64OpGreaterThanBase btcdRV64OpGreaterThan)
    (pays : Pays j 2) :
    Runs j lib btcdRV64OpGreaterThanBase opcodeArgs 0xa0 :=
  (numbers_run greaterThan_code known.needs (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a > b)))
    pays.1 pays.2).runs greaterThan_stack

/-- OP_LESSTHANOREQUAL from entry to return. -/
theorem lessThanOrEqual_runs
    (known : Known j lib btcdRV64OpLessThanOrEqualBase btcdRV64OpLessThanOrEqual)
    (pays : Pays j 2) :
    Runs j lib btcdRV64OpLessThanOrEqualBase opcodeArgs 0xa1 :=
  (numbers_run lessThanOrEqual_code known.needs (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a ≤ b)))
    pays.1 pays.2).runs lessThanOrEqual_stack

/-- OP_GREATERTHANOREQUAL from entry to return. -/
theorem greaterThanOrEqual_runs
    (known : Known j lib btcdRV64OpGreaterThanOrEqualBase btcdRV64OpGreaterThanOrEqual)
    (pays : Pays j 2) :
    Runs j lib btcdRV64OpGreaterThanOrEqualBase opcodeArgs 0xa2 :=
  (numbers_run greaterThanOrEqual_code known.needs (by decide) (by decide)
    (fun _ => numbers_binary (g := fun a b => boolNumber (a ≥ b)))
    pays.1 pays.2).runs greaterThanOrEqual_stack

/-- OP_MIN from entry to return. -/
theorem min_runs (known : Known j lib btcdRV64OpMinBase btcdRV64OpMin) (pays : Pays j 2) :
    Runs j lib btcdRV64OpMinBase opcodeArgs 0xa3 :=
  (numbers_run min_code known.needs (by decide) (by decide)
    (fun _ => numbers_binary (g := (fun a b => if a < b then a else b)))
    pays.1 pays.2).runs min_stack

/-- OP_MAX from entry to return. -/
theorem max_runs (known : Known j lib btcdRV64OpMaxBase btcdRV64OpMax) (pays : Pays j 2) :
    Runs j lib btcdRV64OpMaxBase opcodeArgs 0xa4 :=
  (numbers_run max_code known.needs (by decide) (by decide)
    (fun _ => numbers_binary (g := (fun a b => if a > b then a else b)))
    pays.1 pays.2).runs max_stack

/-- OP_WITHIN from entry to return. -/
theorem within_runs (known : Known j lib btcdRV64OpWithinBase btcdRV64OpWithin) (pays : Pays j 3) :
    Runs j lib btcdRV64OpWithinBase opcodeArgs 0xa5 :=
  (numbers_run within_code known.needs (by decide) (by decide)
    (fun _ => numbers_within) pays.1 pays.2).runs within_onStack

end BtcLean.Impl.ISA.RV64.Arithmetic
