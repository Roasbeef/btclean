import BtcLean.Impl.ISA.LoopHoard
import BtcLean.Impl.ISA.LoopVisit
import BtcLean.Impl.ISA.Spend.Parse

/-!
  # What an opcode of btcd finds, for stacks of any size

  The first opcode of a witness script can start with more than 1,000 items.
  Then the table of the main stack may have no room for the result. This module
  states what holds in every case. The room is a separate condition.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Opcode)

/-- What holds at the entry of an opcode function, for stacks of any size. -/
structure Poised (j : Job) (v : Visit) (m : Memory) : Prop where
  /-- The stack area, the goroutine and the inputs. The area ends after the
  return link and the five argument slots. -/
  frame : GoFrame j.p j.H v.a v.g v.I m m
  /-- The size of the area. -/
  area : j.need ≤ v.a.depth ∧ v.a.top = 48
  /-- The memory holds the state of the rule. -/
  holds : Holds j.p j.H v.a v.I j.ctx j.pl v.conds v.room v.st m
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
  /-- There is enough heap for one opcode, and the reserve is there. -/
  rich : j.fee + j.hoard v.st.validationWeight v.room ≤ j.H.room m

/-- There is enough heap for one opcode. -/
theorem Poised.enough {j : Job} {v : Visit} {m : Memory} (h : Poised j v m) :
    j.fee ≤ j.H.room m := (Nat.le_add_right _ _).trans h.rich

end BtcLean.Impl.ISA.Loop
