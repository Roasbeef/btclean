import BtcLean.Impl.ISA.SigAddImages
import BtcLean.Impl.ISA.X86.OpTapscriptStart

/-!
  # The frame of btcd's CHECKSIGADD opcode on x86-64

  OP_CHECKSIGADD pops the public key, a number and the signature. Its frame holds
  the slices of the key and of the signature, the number, the engine and the
  address of the data stack.

  Checked claims:
  * The known words and the parts that the opcode may change have fixed places.
-/

namespace BtcLean.Impl.ISA.X86.SigAdd

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot

/-- The linked address of the opcode. -/
abbrev sigAdd : Word := btcdAMD64OpcodeCheckSigAddBase

/-- The code of the opcode. -/
abbrev addText : Word × Array (BitVec 8) := (sigAdd, btcdAMD64OpcodeCheckSigAdd)

/-- The parts of the stack that the opcode may change. -/
def addArea : List (Nat × Nat) := [(0, 1016), (1024, 40)]

/-- The state of the opcode with one control state. -/
abbrev InAdd := ReadyIn 1064 addArea

/-- The words that the opcode keeps until its end: the return address, the
engine, the data stack in the engine and the number. -/
abbrev kept (q : SigParse.Args) (link num : Word) : Fields :=
  [(1016, 8, link), (1056, 8, q.vm), (688, 8, q.vm + 288), (376, 8, num)]

/-- The words of the frame before the second item is popped as the signature. -/
abbrev popped (q : SigParse.Args) (link num : Word) (key : List UInt8) : Fields :=
  [(368, 8, q.keyCap), (352, 8, word key.length), (392, 8, q.key)] ++ kept q link num

/-- The words of the frame during the choice of the verifier. -/
abbrev held (q : SigParse.Args) (link num : Word) (sig key : List UInt8) : Fields :=
  [(344, 8, word sig.length), (384, 8, q.sig), (360, 8, q.sigCap)] ++ popped q link num key

end BtcLean.Impl.ISA.X86.SigAdd
