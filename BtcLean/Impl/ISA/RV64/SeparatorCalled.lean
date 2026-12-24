import BtcLean.Impl.ISA.RV64.SeparatorState

/-!
  # The entry of the tokenizer call in RV64 removeOpcodeRaw

  The loop saves its registers and calls the linked tokenizer on its local
  record.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (stripInvoke stripLocal)
open BtcLean.Script (Token)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {c : Call} {code out rest : List UInt8}
  {m : Memory} {pos : Nat} {changed : Bool} {buf : Word} {s : State} {tok : Token}

/-- The entry of the tokenizer with the saved loop registers. -/
structure Called (p : Permissions) (H : GoHeap) (c : Call) (code : List UInt8)
    (m : Memory) (pos : Nat) (out : List UInt8) (changed : Bool) (buf : Word) (s : State) : Prop
    extends Running p H c code m out changed buf s where
  /-- Execution is at the tokenizer. -/
  pc : s.pc = btcdRV64NextBase
  /-- The link leads back to the loop. -/
  link : s.regs 1 = btcdRV64RemoveOpcodeRawBase + 172
  /-- The tokenizer receives the local record. -/
  receiver : s.regs 10 = c.sp + 88
  /-- The record stands at the cursor. -/
  input : Input s.mem (c.sp + 88) c.src btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
    btcdRV64Barrier code pos c.cap
  /-- The saved loop registers. -/
  saved : Locals c.sp buf code.length pos out.length changed s.mem

end BtcLean.Impl.ISA.RV64.Separators
