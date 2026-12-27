import BtcLean.Impl.ISA.LoopDecoded
import BtcLean.Impl.ISA.X86.LoopOpcode

/-!
  # The entry of btcd's executeOpcode on x86-64

  Step calls executeOpcode after the tokenizer has read an opcode. The state at
  the entry does not say that the stacks have room for the opcode, because a
  witness script can start with more items than the limit.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record)

/-- The state at the entry of executeOpcode for any number of items. -/
structure AtDecoded (j : Job) (v : Visit) (s : State) : Prop where
  /-- Execution is at the entry, with the stack pointer and the goroutine. -/
  run : Runs btcdAMD64ExecuteOpcodeBase v.a.sp v.g s
  /-- The return address is canonical. -/
  canonical : (readLE s.mem v.a.sp 8).toNat < 2 ^ 47
  /-- The permitted addresses are user addresses. -/
  user : Canonical j.p
  /-- The arguments. -/
  args : dispatchArgs j.pl.vm (record btcdAMD64OpcodesBase v.op) v.data s.regs
  /-- The memory. -/
  decoded : Decoded j v s.mem

end BtcLean.Impl.ISA.X86.Loop
