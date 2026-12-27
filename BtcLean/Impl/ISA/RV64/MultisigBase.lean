import BtcLean.Impl.ISA.MultisigCall
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.MultisigOperand
import BtcLean.Impl.ISA.RV64.BaseVerifyCall
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.ParsePlace

/-!
  # The engine and the code of btcd's RV64 opcodeCheckMultiSig

  The opcode first takes all operands off the main stack. For these steps it
  needs the engine, the linked code and the type descriptors. This does not
  depend on the operands, so it also covers a stack that is too short.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- All linked code that the opcode runs, up to the library calls. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64OpCheckMultiSigBase, btcdRV64OpCheckMultiSig),
    (btcdRV64StackPopIntBase, btcdRV64StackPopInt), (btcdRV64NipNBase, btcdRV64NipN),
    (btcdRV64MakeScriptNumBase, btcdRV64MakeScriptNum)] ++ SigParse.texts ++ BaseVerify.texts

/-- The type descriptors and the constants that the opcode names. -/
def datas : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType),
    (btcdRV64ParsedSigPointerTypeBase, btcdRV64ParsedSigPointerType),
    (btcdRV64ParsedSigTypeBase, btcdRV64ParsedSigType),
    (btcdRV64TrueTypeBase, btcdRV64TrueType)] ++ SigParse.data ++ Legacy.types

/-- The two words of the engine that the opcode writes. -/
def gaps (vm : Word) : List (Word × Nat) := [(vm + 296, 8), (vm + 376, 8)]

/-- The inputs that do not depend on the operands, with their values at the first
instruction of the opcode. -/
structure Base (p : Permissions) (I : Word → Prop) (c : Call) (start : Memory) : Prop where
  /-- The engine can be read and written, and it is aligned. -/
  engine : Span p.readable c.vm 440 ∧ Span p.writable c.vm 440 ∧ c.vm.toNat % 8 = 0
  /-- The array of the main stack is aligned. -/
  even : c.main.toNat % 8 = 0
  /-- The other words of the engine are inputs. -/
  fixed : Span I c.vm 296 ∧ Span I (c.vm + 304) 72 ∧ Span I (c.vm + 384) 56
  /-- No input lies in the two written words. -/
  gap : ∀ x, I x → Outside (gaps c.vm) x
  /-- Numbers need not have their minimal encoding. -/
  lax : readLE start (c.vm + 312) 1 = 0
  /-- There is no Taproot context. -/
  tap : readLE start (c.vm + 424) 8 = 0
  /-- The array and the capacity of the main stack. -/
  header : readLE start (c.vm + 288) 8 = c.main ∧ readLE start (c.vm + 304) 8 = word c.rows
  /-- The write barrier is off. -/
  barrier : Span (Seen p I) btcdRV64Barrier 4 ∧ readLE start btcdRV64Barrier 4 = 0
  /-- The type descriptors and constants. -/
  data : ∀ t ∈ datas, Constant p I start t
  /-- The code. -/
  text : ∀ t ∈ texts, Linked p I start t

end BtcLean.Impl.ISA.RV64.Multisig
