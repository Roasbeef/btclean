import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.X86.OpCheckSigImage

/-!
  # The code and constants of btcd's x86-64 opcodeCheckMultiSig

  The opcode shares most of its callees with opcodeCheckSig. It also takes two
  numbers from the stack and allocates two tables and one record per signature.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code that opcodeCheckSig does not use. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64OpCheckMultiSigBase, btcdAMD64OpCheckMultiSig),
    (btcdAMD64StackPopIntBase, btcdAMD64StackPopInt),
    (btcdAMD64MakeScriptNumBase, btcdAMD64MakeScriptNum)]

/-- The type descriptors that opcodeCheckSig does not use. -/
def tables : List (Word × Array (BitVec 8)) :=
  [(GoElement.slice.base, GoElement.slice.image),
    (GoElement.parsedPointer.base, GoElement.parsedPointer.image),
    (GoType.parsed.base, GoType.parsed.image)]

/-- The code and the constants are loaded. -/
structure Image (p : Permissions) (I : Word → Prop) (start : Memory) : Prop
    extends OpCheckSig.Image p I start where
  /-- The code of the opcode and of its numbers. -/
  opcode : ∀ t ∈ texts, Linked p I start t
  /-- The descriptors of its tables and records. -/
  descriptors : ∀ t ∈ tables, Constant p I start t

end BtcLean.Impl.ISA.X86.Multisig
