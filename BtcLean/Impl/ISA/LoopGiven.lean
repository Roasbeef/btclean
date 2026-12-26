import BtcLean.Impl.ISA.LoopAdds
import BtcLean.Impl.ISA.LoopPoised
import BtcLean.Script.Interpreter.Step

/-!
  # What an opcode of btcd finds and what it has to leave

  The loop calls one function for each opcode. This module states the contract
  of that function on the memory. A module for each architecture adds the
  registers.

  The contract asks for the result of the Script rule and for a bound on the
  change of memory. The opcode may write its argument slots, the cells of the
  engine and of the stacks, and new heap objects.

  Checked claims:
  * For an opcode that is not conditional the rule of the loop is the rule for
    an executed opcode.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState Opcode ScriptError)
open BtcLean.Script.Interpreter (conditional execute)

/-- The Script rule for an opcode that reaches the dispatcher. In a branch that
does not run, only the conditional opcodes get there. -/
def opcodeRule (ctx : Context) (op : UInt8) (data : List UInt8) (next : Nat) (st : ExecState) :
    Except ScriptError ExecState :=
  if st.conditions.all id then execute ctx data next (Opcode.ofByte op) st
  else conditional ctx (Opcode.ofByte op) false st

/-- What holds at the entry of an opcode function. -/
structure Given (j : Job) (v : Visit) (m : Memory) : Prop extends Poised j v m where
  /-- The arrays of the two stacks have room for the opcode. -/
  small : Roomy j.pl v.st v.op

/-- The memory after an opcode function. The word `err` is the type word of the
error that it returns, and nil is zero. After a success the memory holds the
new state of the rule. The set `J` has new bytes that nothing writes again, for
example the bytes of a new stack item. The array of the open conditionals is the
old one or a new object. After an error only the bound on the changes
matters. -/
def After (j : Job) (v : Visit) (m : Memory) (out : Except ScriptError ExecState) (err : Word)
    (heap : Memory) : Prop :=
  GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) j.fee m heap ∧
    match out with
    | .ok st => err = 0 ∧ ∃ (J : Word → Prop) (conds : Word) (room : Nat),
        (∀ x, J x → j.H.live heap x ∧ ¬j.H.live m x) ∧
        ((conds = v.conds ∧ room = v.room) ∨ ∀ i < 8 * room, ¬j.H.live m (conds + word i)) ∧
        Holds j.p j.H v.a (fun x => v.I x ∨ J x) j.ctx j.pl conds room st heap
    | .error _ => err ≠ 0

variable {j : Job} {v : Visit} {m : Memory}

/-- An opcode that is not conditional runs only in a branch that runs. -/
theorem Given.executed (h : Given j v m) (op : (Opcode.ofByte v.op).isConditional = false) :
    v.st.conditions.all id = true ∧
      opcodeRule j.ctx v.op v.data.bytes v.next v.st =
        execute j.ctx v.data.bytes v.next (Opcode.ofByte v.op) v.st := by
  have all := h.reached.resolve_right fun c => by rw [op] at c; cases c
  exact ⟨all, ite_eq_left all⟩

end BtcLean.Impl.ISA.Loop
