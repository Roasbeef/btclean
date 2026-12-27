import BtcLean.Impl.ISA.LoopHoard
import BtcLean.Impl.ISA.LoopVisit
import BtcLean.Impl.ISA.Spend.Parse

/-!
  # What btcd's executeOpcode finds, for stacks of any size

  The first opcode of a witness script can start with more than 1,000 items.
  This module states what holds after the tokenizer read an opcode, also if the
  table of the main stack has no room for the result.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What holds at the entry of executeOpcode, for stacks of any size. -/
structure Decoded (j : Job) (v : Visit) (m : Memory) : Prop where
  /-- The stack area, the goroutine and the inputs. -/
  frame : GoFrame j.p j.H v.a v.g v.I m m
  /-- The size of the area. -/
  area : j.need ≤ v.a.depth ∧ v.a.top = 48
  /-- The memory holds the state of the rule. -/
  holds : Holds j.p j.H v.a v.I j.ctx j.pl v.conds v.room v.st m
  /-- The slice of the pushed bytes. -/
  data : Span (Seen j.p v.I) v.data.ptr v.data.bytes.length ∧
    ∀ i (h : i < v.data.bytes.length), m (v.data.ptr + word i) = v.data.bytes[i].toBitVec
  /-- Its size. -/
  size : v.data.bytes.length ≤ v.data.cap ∧ v.data.cap < 2 ^ 63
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
  /-- The other premises of the opcode proofs. -/
  extra : j.extra v.I m
  /-- There is enough heap for one opcode, and the reserve is there. -/
  rich : j.fee + j.hoard v.st.validationWeight v.room ≤ j.H.room m

/-- There is enough heap for one opcode. -/
theorem Decoded.enough {j : Job} {v : Visit} {m : Memory} (h : Decoded j v m) :
    j.fee ≤ j.H.room m := (Nat.le_add_right _ _).trans h.rich

end BtcLean.Impl.ISA.Loop
