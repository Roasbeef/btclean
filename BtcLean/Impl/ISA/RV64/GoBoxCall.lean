import BtcLean.Impl.ISA.RV64.GoSlice
import BtcLean.Impl.ISA.SignatureImages

/-!
  # The entry of the Go conversion of a script error

  btcd builds a script error on its stack and calls runtime.convT. This module
  states the condition of the call.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The entry condition of the conversion of one script error. -/
structure BoxCall (p : Permissions) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64ConvTBase
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64ConvTBase btcdRV64ConvT s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The type is the linked descriptor of a script error. -/
  type : s.regs 10 = btcdRV64ScriptErrorTypeBase ∧
    Mapped btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType s.mem
  /-- The descriptor can be read. -/
  read : Span p.readable btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType.size
  /-- The three words of the error can be read. -/
  value : (s.regs 11).toNat % 8 = 0 ∧ Span p.readable (s.regs 11) 24

end BtcLean.Impl.ISA.RV64
