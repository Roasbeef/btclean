import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.X86.GoOpcodes
import BtcLean.Impl.ISA.X86.GoType
import BtcLean.Impl.ISA.X86.GoElement

/-!
  # The linked image of a P2SH spend on x86-64

  This lists the code and the constants that btcd's engine uses for a P2SH
  spend besides the signature check: the opcodes of the locking script and of a
  key-hash redeem script, and the steps from one script to the next.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record)

/-- The code outside the signature check. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64EngineStepBase, btcdAMD64EngineStep),
    (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop),
    (btcdAMD64ExecuteBase, btcdAMD64Execute),
    (btcdAMD64OpcodeHash160Base, btcdAMD64OpcodeHash160),
    (btcdAMD64OpcodeEqualBase, btcdAMD64OpcodeEqual),
    (btcdAMD64OpcodeEqualVerifyBase, btcdAMD64OpcodeEqualVerify),
    (btcdAMD64AbstractVerifyBase, btcdAMD64AbstractVerify),
    (btcdAMD64PopBoolBase, btcdAMD64PopBool),
    (btcdAMD64NipNBase, btcdAMD64NipN),
    (btcdAMD64DropNBase, btcdAMD64DropN),
    (btcdAMD64GetStackBase, btcdAMD64GetStack),
    (btcdAMD64SetStackBase, btcdAMD64SetStack),
    (btcdAMD64CheckErrorConditionBase, btcdAMD64CheckErrorCondition),
    (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses),
    (btcdAMD64NextBase, btcdAMD64Next),
    (btcdAMD64Hash160Base, btcdAMD64Hash160),
    (btcdAMD64MemEqualBase, btcdAMD64MemEqual),
    (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody),
    (btcdAMD64NewObjectBase, btcdAMD64NewObject),
    (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice),
    (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice),
    (btcdAMD64ConcatString2Base, btcdAMD64ConcatString2),
    (btcdAMD64ConvTBase, btcdAMD64ConvT)]

/-- The type descriptors and two strings. -/
def tables : List (Word × Array (BitVec 8)) :=
  [(GoType.twenty.base, GoType.twenty.image),
    (GoType.one.base, GoType.one.image),
    (GoElement.bytes.base, GoElement.bytes.image),
    (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType),
    (btcdAMD64EqualVerifyNameBase, btcdAMD64EqualVerifyName),
    (btcdAMD64VerifyFailedBase, btcdAMD64VerifyFailed)]

/-- The code and the constants are loaded. -/
structure Image (p : Permissions) (I : Word → Prop) (start : Memory) : Prop where
  /-- Every address with a permission is a user address. -/
  user : Canonical p
  /-- The code. -/
  code : ∀ t ∈ texts, Linked p I start t
  /-- The type descriptors and two strings. -/
  data : ∀ t ∈ tables, Constant p I start t
  /-- The opcode tables and the write barrier flag. -/
  opcodes : Opcodes p I start
  /-- The table entry of EQUALVERIFY refers to its name. -/
  named : readLE start (record btcdAMD64OpcodesBase 136 + 8) 8 = btcdAMD64EqualVerifyNameBase ∧
    readLE start (record btcdAMD64OpcodesBase 136 + 16) 8 = 14

end BtcLean.Impl.ISA.X86.PayToHash
