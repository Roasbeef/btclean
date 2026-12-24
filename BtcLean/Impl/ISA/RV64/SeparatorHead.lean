import BtcLean.Impl.ISA.RV64.SeparatorRunning

/-!
  # The head of the RV64 separator loop

  The loop comes back here before each call of the tokenizer.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

/-- The loop head before a tokenizer call. -/
structure Head (p : Permissions) (H : GoHeap) (c : Call) (code : List UInt8)
    (m : Memory) (pos : Nat) (out : List UInt8) (changed : Bool) (buf : Word) (s : State) : Prop
    extends Running p H c code m out changed buf s where
  /-- The removal invariant. -/
  plan : Spend.Stripping code pos out changed
  /-- Execution is at the loop head. -/
  pc : s.pc = btcdRV64RemoveOpcodeRawBase + 158
  /-- The tokenizer stands at the cursor. -/
  input : Input s.mem (c.sp + 88) c.src btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
    btcdRV64Barrier code pos c.cap
  /-- The tokenizer address. -/
  tok : s.regs 5 = c.sp + 88
  /-- The previous boundary. -/
  last : s.regs 6 = word pos
  /-- The output pointer. -/
  bufAt : s.regs 7 = buf
  /-- The output capacity. -/
  capAt : changed = true → s.regs 8 = word code.length
  /-- The output length. -/
  lenAt : changed = true → s.regs 9 = word out.length

end BtcLean.Impl.ISA.RV64.Separators
