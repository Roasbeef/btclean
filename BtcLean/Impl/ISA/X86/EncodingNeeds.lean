import BtcLean.Impl.ISA.X86.GoBoxes

/-!
  # What the encoding checks of btcd need on x86-64

  This record collects the linked code of the two checks and the conversion of
  a script error by the runtime.
-/

namespace BtcLean.Impl.ISA.X86.SigParse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code and the runtime with `depth` bytes of stack below the return
address of its conversion. -/
structure Checks (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- The addresses are canonical. -/
  user : Canonical p
  /-- The code of CheckSignatureEncoding. -/
  signature : Linked p I start
    (btcdAMD64CheckSignatureEncodingBase, btcdAMD64CheckSignatureEncoding)
  /-- The code of CheckPubKeyEncoding. -/
  key : Linked p I start (btcdAMD64CheckPubKeyEncodingBase, btcdAMD64CheckPubKeyEncoding)
  /-- The code of the conversion. -/
  convert : Linked p I start (btcdAMD64ConvTBase, btcdAMD64ConvT)
  /-- The descriptor of a script error. -/
  type : Constant p I start (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType)
  /-- The runtime converts script errors. -/
  boxes : Boxes p lib H depth

end BtcLean.Impl.ISA.X86.SigParse
