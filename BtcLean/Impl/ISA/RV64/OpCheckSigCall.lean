import BtcLean.Impl.ISA.RV64.BaseVerifyCall
import BtcLean.Impl.ISA.RV64.ParserArgs
import BtcLean.Impl.ISA.RV64.RecordCursor
import BtcLean.Impl.ISA.SignatureImages

/-!
  # The addresses of one RV64 CHECKSIG opcode call

  btcd's opcodeCheckSig pops the key and the signature from the stack and then
  checks them against the script code. This module names the addresses that
  the check depends on, from the point after both pops. It also lists the
  linked code of the opcode outside the parser.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The addresses and the index of one call. -/
structure Call where
  /-- The current goroutine. -/
  thread : Word
  /-- The return link of the opcode. -/
  back : Word
  /-- The return link that the caller has saved in its own frame. -/
  outer : Word
  /-- The script engine. -/
  vm : Word
  /-- The key and the signature. -/
  slices : SigParse.Args
  /-- The current script and the last executed OP_CODESEPARATOR. -/
  cur : SigParse.Cursor
  /-- The signed input. -/
  index : Nat
  /-- The script belongs to a witness program of version zero. -/
  witness : Bool := false
  /-- The rows of the main stack. -/
  rows : Nat := 1003

/-- The linked code of the opcode, of its error path and of the signature
check. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig),
    (btcdRV64SigVerifierVerifyBase, btcdRV64SigVerifierVerify),
    (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline),
    (btcdRV64NewObjectBase, btcdRV64NewObject),
    (btcdRV64ErrorsAsTrampolineBase, btcdRV64ErrorsAsTrampoline),
    (btcdRV64ErrorsAsBase, btcdRV64ErrorsAs)] ++ BaseVerify.texts

end BtcLean.Impl.ISA.RV64.OpCheckSig
