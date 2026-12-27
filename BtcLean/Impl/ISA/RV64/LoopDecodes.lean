import BtcLean.Impl.ISA.LoopDecoded
import BtcLean.Impl.ISA.RV64.LoopOpcode

/-!
  # The first instruction of btcd's executeOpcode on RV64

  Step passes the engine, the opcode record and the data of the token. The two
  stacks can hold any number of items.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record)

/-- The state at the first instruction of executeOpcode, for any number of items. -/
structure Decodes (j : Job) (v : Visit) (s : State) : Prop where
  /-- Execution is at the entry. -/
  pc : s.pc = btcdRV64ExecuteOpcodeBase
  /-- The return link is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The stack pointer. -/
  stack : s.regs 2 = v.a.sp
  /-- The goroutine. -/
  thread : s.regs 27 = v.g
  /-- The arguments. -/
  args : dispatchArgs j.pl.vm (record btcdRV64OpcodesBase v.op) v.data s.regs
  /-- The memory. -/
  decoded : Decoded j v s.mem

end BtcLean.Impl.ISA.RV64.Loop
