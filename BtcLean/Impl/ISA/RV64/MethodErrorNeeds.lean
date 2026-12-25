import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.RV64.GoBox
import BtcLean.Impl.ISA.RV64.MethodCopy

/-!
  # What a stack method needs to return an error on RV64

  This module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- What a routine needs to return a script error. -/
structure ErrorNeeds (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The code that converts an error. -/
  box : Linked p I start (btcdRV64ConvTBase, btcdRV64ConvT)
  /-- The trampoline to it. -/
  boxJump : Linked p I start (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline)
  /-- The library serves the conversion. -/
  boxes : Boxes p lib H
  /-- The descriptor of the script error. -/
  type : Constant p I start (btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType)

end BtcLean.Impl.ISA.RV64.Method
