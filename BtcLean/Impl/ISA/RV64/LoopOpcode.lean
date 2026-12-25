import BtcLean.Impl.ISA.LoopStackAfter
import BtcLean.Impl.ISA.RV64.GoEnter

/-!
  # What one opcode function of btcd has to do on RV64

  btcd's dispatcher calls the functions of the opcodes in two ways. Most of
  them get the opcode record, the pushed bytes and the engine. The functions of
  the stack type get the stack and a number. Both kinds return an error in
  registers 10 and 11.

  A proof of an opcode shows `Runs` for its function. The loop turns this into
  a proof for the dispatcher and needs nothing else from it.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script (ExecState ScriptError)

/-- The argument registers of a function in terms of the engine, the opcode
record and the pushed bytes. -/
abbrev Args := Word → Word → Item → (Nat → Word) → Prop

/-- The arguments of an opcode function: the opcode record, the pushed bytes
and the engine. -/
def opcodeArgs : Args := fun vm op data r =>
  r 10 = op ∧ r 11 = data.ptr ∧ r 12 = word data.bytes.length ∧ r 13 = word data.cap ∧ r 14 = vm

/-- The arguments of a method of the main stack that takes a number. -/
def stackArgs (n : Nat) : Args := fun vm _ _ r => r 10 = vm + 288 ∧ r 11 = word n

/-- The arguments of the dispatcher: the engine, the opcode record and the
pushed bytes. -/
def dispatchArgs : Args := fun vm op data r =>
  r 10 = vm ∧ r 11 = op ∧ r 12 = data.ptr ∧ r 13 = word data.bytes.length ∧ r 14 = word data.cap

/-- The state at the first instruction of a function. -/
structure Entered (j : Job) (v : Visit) (base : Word) (args : Args) (s : State) : Prop where
  /-- Execution is at the entry. -/
  pc : s.pc = base
  /-- The return link is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The stack pointer. -/
  stack : s.regs 2 = v.a.sp
  /-- The goroutine. -/
  thread : s.regs 27 = v.g
  /-- The arguments. -/
  args : args j.pl.vm (record btcdRV64OpcodesBase v.op) v.data s.regs
  /-- The memory. -/
  given : Given j v s.mem

/-- The function at `base` does what the Script rule says for the opcode `op`.
Every run returns to its caller, with nil and the new state of the rule or with
an error, and it returns an error if and only if the rule fails. -/
def Runs (j : Job) (lib : Library) (base : Word) (args : Args) (op : UInt8) : Prop :=
  ∀ (v : Visit) (s : State), v.op = op → Entered j v base args s →
    Served j.p lib (fun t => Back s t ∧
      After j v s.mem (opcodeRule j.ctx op v.data.bytes v.next v.st) (t.regs 10) t.mem) s

/-- The same for an opcode that only uses the main stack. The function `rule`
gives the new stack. -/
def StackRuns (j : Job) (lib : Library) (base : Word) (args : Args) (op : UInt8)
    (rule : List UInt8 → List (List UInt8) → Except ScriptError (List (List UInt8))) : Prop :=
  ∀ (v : Visit) (s : State), v.op = op → Entered j v base args s →
    Served j.p lib (fun t => Back s t ∧
      StackAfter j v s.mem (rule v.data.bytes v.st.stack) (t.regs 10) t.mem) s

end BtcLean.Impl.ISA.RV64.Loop
