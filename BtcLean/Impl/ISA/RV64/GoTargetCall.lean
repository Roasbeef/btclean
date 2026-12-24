import BtcLean.Impl.ISA.RV64.GoBoxCall

/-!
  # The entry of the Go allocation of an empty script error

  When the verifier constructor fails, btcd asks errors.As whether the error
  is a script error. It first calls runtime.newobject for the variable that
  receives the answer.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The entry condition of the allocation of one empty script error. -/
structure TargetCall (p : Permissions) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64NewObjectBase
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64NewObjectBase btcdRV64NewObject s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The type is the linked descriptor of a script error. -/
  type : s.regs 10 = btcdRV64ScriptErrorTypeBase ∧
    Mapped btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType s.mem
  /-- The descriptor can be read. -/
  read : Span p.readable btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType.size

end BtcLean.Impl.ISA.RV64
