import BtcLean.Impl.ISA.LoopAdds
import BtcLean.Impl.ISA.LoopVisit
import BtcLean.Impl.ISA.Spend.Parse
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
structure Given (j : Job) (v : Visit) (m : Memory) : Prop where
  /-- The stack area, the goroutine and the inputs. The area ends after the
  return link and the five argument slots. -/
  frame : GoFrame j.p j.H v.a v.g v.I m m
  /-- The size of the area. -/
  area : j.need ≤ v.a.depth ∧ v.a.top = 48
  /-- The memory holds the state of the rule. -/
  holds : Holds j.p j.H v.a v.I j.ctx j.pl v.conds v.room v.st m
  /-- The arrays of the two stacks have room for the opcode. -/
  small : Roomy j.pl v.st v.op
  /-- The pushed bytes. -/
  data : v.data.At j.p v.I m
  /-- Only a data push has pushed bytes. -/
  plain : v.op = 0 ∨ 78 < v.op.toNat → v.data.bytes = []
  /-- The position after the opcode, as the tokenizer keeps it. -/
  next : readLE m (j.pl.vm + 204) 4 = word v.next ∧ v.next ≤ j.ctx.script.length
  /-- The number of opcodes before this one. -/
  position : readLE m (j.pl.vm + 208) 4 = word v.st.opcodePosition ∧
    v.st.opcodePosition < v.next
  /-- Every opcode opens at most one conditional. -/
  nested : v.st.conditions.length ≤ v.st.opcodePosition
  /-- The script after the last executed OP_CODESEPARATOR parses. -/
  parses : Spend.Parses (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter)))
  /-- The script after that OP_CODESEPARATOR contains the running opcode. -/
  running : ∃ t ∈ Script.Token.readAll
    (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))), t.opcode = v.op
  /-- The rules of the current script. -/
  mode : Mode m j.pl v.op j.ctx.sigVersion
  /-- btcd has rejected the disabled opcodes before. -/
  enabled : (Opcode.ofByte v.op).isDisabled = false
  /-- The branch runs, or the opcode is conditional. -/
  reached : v.st.conditions.all id = true ∨ (Opcode.ofByte v.op).isConditional = true
  /-- The other premises of the opcode proofs. -/
  extra : j.extra v.I m
  /-- There is enough heap for one opcode. -/
  enough : j.fee ≤ j.H.room m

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
