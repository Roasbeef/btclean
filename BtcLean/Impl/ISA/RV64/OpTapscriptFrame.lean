import BtcLean.Impl.ISA.RV64.ReadyCall
import BtcLean.Impl.ISA.RV64.TaprootJumps
import BtcLean.Impl.ISA.SignatureImages

/-!
  # The frame of btcd's CHECKSIG opcode in tapscript on RV64

  After both pops the frame of the opcode holds the slices of the key and of the
  signature, and the engine. The signature is also in registers. The tapscript
  case keeps these words until it calls the constructor of the verifier.

  Checked claims:
  * The known words and the parts that the opcode may change have fixed places.
-/

namespace BtcLean.Impl.ISA.RV64.OpTapscript

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The linked address of the opcode. -/
abbrev checkSig : Word := btcdRV64OpcodeCheckSigBase

/-- The code of the opcode. -/
abbrev opText : Word × Array (BitVec 8) := (checkSig, btcdRV64OpcodeCheckSig)

/-- The parts of the stack that the opcode may change. -/
def opArea : List (Nat × Nat) := [(0, 1056), (1064, 40)]

/-- The state of the opcode at one program counter. -/
abbrev InOp := ReadyIn 1104 opArea

/-- The operands of the opcode: the key, the signature and the engine. -/
structure Operands where
  /-- The first byte of the public key. -/
  key : Word
  /-- The capacity of the key slice. -/
  keyCap : Word
  /-- The first byte of the signature. -/
  sig : Word
  /-- The capacity of the signature slice. -/
  sigCap : Word
  /-- The script engine. -/
  vm : Word

/-- The words that the opcode keeps until its end: the return address, the
engine and the length of the signature. -/
abbrev kept (q : Operands) (link : Word) (sig : List UInt8) : Fields :=
  [(0, 8, link), (1096, 8, q.vm), (360, 8, word sig.length)]

/-- The words of the frame during the choice of the verifier. -/
abbrev held (q : Operands) (link : Word) (sig key : List UInt8) : Fields :=
  [(0, 8, link), (1096, 8, q.vm), (360, 8, word sig.length), (376, 8, q.sigCap), (416, 8, q.sig),
    (400, 8, q.keyCap), (368, 8, word key.length), (424, 8, q.key)]

/-- The signature and the engine are in registers. -/
def Loaded (q : Operands) (sig : List UInt8) (r : Nat → Word) : Prop :=
  r 10 = q.sig ∧ r 11 = word sig.length ∧ r 12 = q.sigCap ∧ r 16 = q.vm

/-- The registers hold the arguments of the constructor. -/
def Passes (q : Operands) (key sig : List UInt8) (r : Nat → Word) : Prop :=
  r 10 = q.key ∧ r 11 = word key.length ∧ r 12 = q.keyCap ∧ r 13 = q.sig ∧
    r 14 = word sig.length ∧ r 15 = q.sigCap ∧ r 16 = q.vm

end BtcLean.Impl.ISA.RV64.OpTapscript
