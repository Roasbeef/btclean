import BtcLean.Impl.ISA.LoopVisit
import BtcLean.Script.Token

/-!
  # A place in the script between two opcodes of btcd's loop
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Script (ExecState Token)

/-- The variables between two opcodes: the position in the script, the state of
the rule, and where btcd keeps it. -/
structure Turn where
  /-- The position of the next opcode. -/
  pos : Nat
  /-- The state of the rule. -/
  st : ExecState
  /-- The stack pointer at the entry of Step with the stack below it. -/
  a : StackArea
  /-- The goroutine. -/
  g : Word
  /-- The inputs. The new stack items of each opcode are added to them. -/
  I : Word → Prop
  /-- The array of the open conditionals. -/
  conds : Word
  /-- The number of words in that array. -/
  room : Nat
  /-- The heap that has to be left at the end of the script. -/
  spare : Nat

/-- The visit of the next opcode. Step calls executeOpcode `k` bytes below its
own entry. -/
def Turn.visit (w : Turn) (k next : Nat) (t : Token) (data : Item) : Visit where
  op := t.opcode
  data := data
  next := next
  st := w.st
  a := w.a.callee k (w.a.depth - k) 48
  g := w.g
  I := w.I
  conds := w.conds
  room := w.room

/-- The place after an opcode with the new state `st`. The set `J` has the bytes
of new stack items. -/
def Turn.after (w : Turn) (next : Nat) (st : ExecState) (J : Word → Prop) (conds : Word)
    (room : Nat) : Turn :=
  { w with
    pos := next
    st := { st with opcodePosition := st.opcodePosition + 1 }
    I := fun x => w.I x ∨ J x
    conds := conds
    room := room }

end BtcLean.Impl.ISA.Loop
