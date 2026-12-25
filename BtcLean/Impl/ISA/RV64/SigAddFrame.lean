import BtcLean.Impl.ISA.RV64.OpTapscriptFrame
import BtcLean.Impl.ISA.SigAddImages

/-!
  # The frame of btcd's CHECKSIGADD opcode on RV64

  OP_CHECKSIGADD pops the public key, a number and the signature. Its frame holds
  the slices of the key and of the signature, the number, the engine and the
  address of the data stack.

  Checked claims:
  * The known words and the parts that the opcode may change have fixed places.
-/

namespace BtcLean.Impl.ISA.RV64.SigAdd

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.OpTapscript (Operands)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The linked address of the opcode. -/
abbrev sigAdd : Word := btcdRV64OpcodeCheckSigAddBase

/-- The code of the opcode. -/
abbrev addText : Word × Array (BitVec 8) := (sigAdd, btcdRV64OpcodeCheckSigAdd)

/-- The parts of the stack that the opcode may change. -/
def addArea : List (Nat × Nat) := [(0, 1016), (1024, 40)]

/-- The state of the opcode at one program counter. -/
abbrev InAdd := ReadyIn 1064 addArea

/-- The words that the opcode keeps until its end: the return address, the
engine, the data stack in the engine and the number. -/
abbrev kept (q : Operands) (link num : Word) : Fields :=
  [(0, 8, link), (1056, 8, q.vm), (696, 8, q.vm + 288), (384, 8, num)]

/-- The words of the frame before the second item is popped as the signature. -/
abbrev popped (q : Operands) (link num : Word) (key : List UInt8) : Fields :=
  [(376, 8, q.keyCap), (360, 8, word key.length), (400, 8, q.key)] ++ kept q link num

/-- The words of the frame during the choice of the verifier. -/
abbrev held (q : Operands) (link num : Word) (sig key : List UInt8) : Fields :=
  [(352, 8, word sig.length), (392, 8, q.sig), (368, 8, q.sigCap)] ++ popped q link num key

end BtcLean.Impl.ISA.RV64.SigAdd
