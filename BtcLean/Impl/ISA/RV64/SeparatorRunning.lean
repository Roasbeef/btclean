import BtcLean.Impl.ISA.RV64.SeparatorOutput

/-!
  # The facts that hold everywhere in the RV64 separator loop

  The script and the saved arguments stay the same, and the output is the
  result of the filter so far.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

/-- What holds at every place of the loop. -/
structure Running (p : Permissions) (H : GoHeap) (c : Call) (code : List UInt8)
    (m : Memory) (out : List UInt8) (changed : Bool) (buf : Word) (s : State) : Prop where
  /-- The stack pointer is the frame base. -/
  stack : s.regs 2 = c.sp
  /-- The goroutine register is unchanged. -/
  thread : s.regs 27 = c.thread
  /-- The memory facts of the call. -/
  held : Held c code s.mem
  /-- Safe bytes that belong to the caller are unchanged. -/
  kept : ∀ x, H.Safe c.sp m x → c.Spared x → s.mem x = m x
  /-- The output so far. -/
  output : Output p H m buf code.length out changed s.mem

end BtcLean.Impl.ISA.RV64.Separators
