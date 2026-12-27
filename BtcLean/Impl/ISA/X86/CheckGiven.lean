import BtcLean.Impl.ISA.MultisigCall
import BtcLean.Impl.ISA.Spend.BodySized
import BtcLean.Impl.ISA.X86.MultisigImage
import BtcLean.Impl.ISA.X86.OpCheckSigCalls
import BtcLean.Impl.ISA.X86.StackNeeds

/-!
  # What btcd's x86-64 signature opcodes read outside the Script state

  The loop carries the premises of the opcode proofs from one opcode to the
  next. This is the part for OP_CHECKSIG and OP_CHECKMULTISIG. It covers the
  code, the constants, the transaction and the calls of the runtime and of the
  libraries.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Sized)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

/-- The premises of both signature opcodes for the inputs `I` with the values of
`m`. The engine is at `vm`, and the opcodes check the input `index`. The
library calls get `d` bytes of stack and take at most the four fees from the
heap. The signature cache of the engine is one that `C` allows. -/
structure CheckGiven (p : Permissions) (lib : Library) (H : GoHeap)
    (d fee shaFee checkFee askFee : Nat) (ctx : SpendContext) (vm : Word) (index : Nat)
    (I : Word → Prop) (m : Memory) (C : Word → Prop := (· = 0)) : Prop where
  /-- The code and the constants. -/
  image : Multisig.Image p I m
  /-- The calls that remain. -/
  calls : OpCheckSig.Calls p lib H d fee shaFee checkFee askFee I m C
  /-- The removal of an item from the stack. -/
  stack : StackNeeds p lib H d I m
  /-- The signature cache is one that `C` allows. -/
  cache : C (readLE m (vm + 88) 8)
  /-- The signed input. -/
  index : readLE m (vm + 72) 8 = word index ∧ ctx.index = index ∧
    index < Spend.TxRead.count m (vm + 8 + 8)
  /-- The transaction inside the engine. -/
  tx : Spans (Seen p I) m (vm + 8)
  /-- Its scripts fit their capacities, and it is shorter than 1 GiB. -/
  sized : Sized m (vm + 8)
  /-- It is the transaction of the Script rule. -/
  body : ctx.tx.body = Spend.TxRead.body m (vm + 8)

end BtcLean.Impl.ISA.X86
