import BtcLean.Impl.ISA.LoopOnStack
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # What one opcode function of btcd has to do on x86-64

  The contract is the one of the RV64 module `RV64/LoopOpcode.lean`, and the
  part about the memory is literally the same. Only the registers differ. The
  word at the stack pointer is the return address, so that the argument slots
  start 8 bytes after it, as on RV64. The functions return an error in RAX and
  RBX.

  Checked claims:
  * A proof for the main stack is a proof for the whole state of the loop.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Impl.ISA.TokenizerImages

/-- The argument registers of a function in terms of the engine, the opcode
record and the pushed bytes. -/
abbrev Args := Word → Word → Item → (Nat → Word) → Prop

/-- The arguments of an opcode function: the opcode record in RAX, the pushed
bytes in RBX, RCX and RDI, and the engine in RSI. -/
def opcodeArgs : Args := fun vm op data r =>
  r 0 = op ∧ r 3 = data.ptr ∧ r 1 = word data.bytes.length ∧ r 7 = word data.cap ∧ r 6 = vm

/-- The arguments of a method of the main stack that takes a number: the stack
in RAX and the number in RBX. -/
def stackArgs (n : Nat) : Args := fun vm _ _ r => r 0 = vm + 288 ∧ r 3 = word n

/-- The arguments of the dispatcher: the engine in RAX, the opcode record in RBX
and the pushed bytes in RCX, RDI and RSI. -/
def dispatchArgs : Args := fun vm op data r =>
  r 0 = vm ∧ r 3 = op ∧ r 1 = data.ptr ∧ r 7 = word data.bytes.length ∧ r 6 = word data.cap

/-- The state at the first instruction of a function. -/
structure Entered (j : Job) (v : Visit) (base : Word) (args : Args) (s : State) : Prop where
  /-- Execution is at the entry, with the stack pointer and the goroutine. -/
  run : Runs base v.a.sp v.g s
  /-- The return address is canonical. -/
  canonical : (readLE s.mem v.a.sp 8).toNat < 2 ^ 47
  /-- The permitted addresses are user addresses. -/
  user : Canonical j.p
  /-- The arguments. -/
  args : args j.pl.vm (record btcdAMD64OpcodesBase v.op) v.data s.regs
  /-- The memory. -/
  given : Given j v s.mem

/-- The function at `base` does what the Script rule says for the opcode `op`,
and `err` finds the type word of its error. Every run returns to its caller,
with nil and the new state of the rule or with an error, and it returns an error
if and only if the rule fails. -/
def Leaves (j : Job) (lib : Library) (base : Word) (args : Args) (op : UInt8)
    (err : (Nat → Word) → Word) : Prop :=
  ∀ (v : Visit) (s : State), v.op = op → Entered j v base args s →
    Served j.p lib (fun t => Back s t ∧
      After j v s.mem (opcodeRule j.ctx op v.data.bytes v.next v.st) (err t.regs) t.mem) s

/-- The usual case with the error in RAX. -/
abbrev Handles (j : Job) (lib : Library) (base : Word) (args : Args) (op : UInt8) : Prop :=
  Leaves j lib base args op (· 0)

/-- The same for an opcode that only uses the main stack. The function `rule`
gives the new stack. -/
def StackRuns (j : Job) (lib : Library) (base : Word) (args : Args) (op : UInt8)
    (rule : StackRule) : Prop :=
  ∀ (v : Visit) (s : State), v.op = op → Entered j v base args s →
    Served j.p lib (fun t => Back s t ∧
      StackAfter j v s.mem (rule v.data.bytes v.st.stack) (t.regs 0) t.mem) s

/-- A proof for the main stack is a proof for the whole state of the loop. -/
theorem StackRuns.runs {j : Job} {lib : Library} {op : UInt8} {args : Args} {base : Word}
    {rule : StackRule} (h : StackRuns j lib base args op rule) (same : OnStack j.ctx op rule) :
    Handles j lib base args op := by
  rintro v s rfl entered
  exact (h v s rfl entered).mono fun t ⟨back, done⟩ => ⟨back, same.after entered.given done⟩

end BtcLean.Impl.ISA.X86.Loop
