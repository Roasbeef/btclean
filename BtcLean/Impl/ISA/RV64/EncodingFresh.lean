import BtcLean.Impl.ISA.RV64.EncodingAsked

/-!
  # The error value of an RV64 encoding check

  btcd returns an error as a Go interface value in two registers. It is nil,
  or it points to a script error in a new heap object.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (DerFailure ErrorAt)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {thread vm back ptr : Word}
  {flags : Script.Flags} {m heap : Memory} {spent : Nat} {sig : List UInt8} {s t : State}

/-- A byte of an object that the runtime handed out between two memories, and
that the program may read. -/
structure Fresh (p : Permissions) (H : GoHeap) (m heap : Memory) (x : Word) : Prop where
  /-- The byte can be read. -/
  read : p.readable x
  /-- It was free before. -/
  free : ¬H.live m x
  /-- It is now in use. -/
  live : H.live heap x

/-- An error value in two registers after some steps: nil, or a script error
in a new heap object. -/
def Outcome (p : Permissions) (H : GoHeap) (fault : Option DerFailure) (tag value : Word)
    (m heap : Memory) : Prop :=
  match fault with
  | none => tag = 0 ∧ value = 0
  | some fault => tag = btcdRV64ErrorITabBase ∧ value.toNat % 8 = 0 ∧
      Span (Fresh p H m heap) value 24 ∧
      ErrorAt heap value (word fault.code) fault.message.1 fault.message.2.2

end BtcLean.Impl.ISA.RV64.SigParse
