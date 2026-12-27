import BtcLean.Impl.ISA.GoFrame
import BtcLean.Impl.ISA.LoopHoard
import BtcLean.Impl.ISA.LoopHolds
import BtcLean.Impl.ISA.LoopTurn
import BtcLean.Impl.ISA.Spend.Parse

/-!
  # The state of btcd's loop between two opcodes

  Step reads the next opcode with the tokenizer, calls executeOpcode, checks the
  size of the stacks and counts the step. This module says what holds whenever
  Step starts. The fields of the tokenizer are words that no opcode changes, and
  none of them is an input.

  Checked claims: this module contains only definitions.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)

/-- The slice and the cursor of the tokenizer in the engine. The version is not
read again. -/
def TokenAt (vm text : Word) (size cap pos : Nat) (m : Memory) : Prop :=
  readLE m (vm + 176) 8 = text ∧ readLE m (vm + 184) 8 = word size ∧
    readLE m (vm + 192) 8 = word cap ∧ readLE m (vm + 204) 4 = word pos ∧
    readLE m (vm + 248) 8 = 0

/-- What holds at the entry of Step, for stacks of any size. A witness script can start with
more items than the rule allows after an opcode. -/
structure Primed (j : Job) (w : Turn) (m : Memory) : Prop where
  /-- The stack area, the goroutine and the inputs. The area contains the return
  link and the argument slot of Step. -/
  frame : GoFrame j.p j.H w.a w.g w.I m m
  /-- The size of the area. -/
  area : j.need ≤ w.a.depth ∧ 16 ≤ w.a.top
  /-- The memory holds the state of the rule. -/
  holds : Holds j.p j.H w.a w.I j.ctx j.pl w.conds w.room w.st m
  /-- The tokenizer is before the next opcode, or at the end of the script. -/
  token : TokenAt j.pl.vm j.pl.text j.ctx.script.length j.pl.cap w.pos m ∧
    w.pos ≤ j.ctx.script.length
  /-- The number of the last opcode. It is minus one before the first one. -/
  position : (readLE m (j.pl.vm + 208) 4).truncate 32 + 1 = BitVec.ofNat 32 w.st.opcodePosition ∧
    w.st.opcodePosition ≤ w.pos
  /-- Every opcode opens at most one conditional. -/
  nested : w.st.conditions.length ≤ w.st.opcodePosition
  /-- btcd has parsed the script before. -/
  parsed : Spend.Parses (j.ctx.script.drop w.pos)
  /-- The script after the last executed OP_CODESEPARATOR parses. -/
  parses : Spend.Parses (j.ctx.script.drop (w.st.codeSeparator.elim 0 (·.byteAfter)))
  /-- The opcodes that are left are the last ones after that OP_CODESEPARATOR. -/
  reaches : ∃ before, Token.readAll (j.ctx.script.drop (w.st.codeSeparator.elim 0 (·.byteAfter))) =
    before ++ Token.readAll (j.ctx.script.drop w.pos)
  /-- The rules of the script fit all opcodes that are left. -/
  mode : ∀ t ∈ Token.readAll (j.ctx.script.drop w.pos), Mode m j.pl t.opcode j.ctx.sigVersion
  /-- The other premises of the opcode proofs. -/
  extra : j.extra w.I m
  /-- There is enough heap for every opcode that is left, and the reserve is there. -/
  enough : (j.ctx.script.length - w.pos) * j.fee + j.hoard w.st.validationWeight w.room +
    w.spare ≤ j.H.room m

end BtcLean.Impl.ISA.Loop
