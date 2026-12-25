import BtcLean.Impl.ISA.Names
import BtcLean.Impl.ISA.X86.GoBoxes
import BtcLean.Impl.ISA.X86.LoopJoin
import BtcLean.Impl.ISA.X86.PayToHashConcat
/-!
  # What an error in btcd's x86-64 script loop needs

  executeOpcode and the dispatcher join a message from constant strings and the
  name of the opcode. The runtime then converts the script error to an interface
  value.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (Names Permitted amdData)

/-- What the blocks need that build a script error. -/
structure ErrorCode (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The code that converts an error. -/
  box : Linked p I start (btcdAMD64ConvTBase, btcdAMD64ConvT)
  /-- The library serves the conversion. -/
  boxes : Boxes p lib H d
  /-- The descriptor of the script error. -/
  type : Constant p I start (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType)
  /-- The code that joins two strings. -/
  join : Linked p I start (btcdAMD64ConcatString2Base, btcdAMD64ConcatString2)
  /-- The library serves it. -/
  joins : PayToHash.Concats p lib H d
  /-- The code that joins four strings. -/
  joinFour : Linked p I start (btcdAMD64ConcatString4Base, btcdAMD64ConcatString4)
  /-- The library serves it. -/
  joinsFour : JoinsFour p lib H d
  /-- The names of the opcodes lie in the constant data. -/
  names : Names start btcdAMD64OpcodesBase amdData
  /-- The constant data can be read. -/
  data : Permitted p.readable amdData

end BtcLean.Impl.ISA.X86.Loop
