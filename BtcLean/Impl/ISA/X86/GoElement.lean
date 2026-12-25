import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.StackArea

/-!
  # The element types of Go slices on x86-64

  btcd asks runtime.makeslice for bytes and for the tables and records of a
  transaction copy. opcodeCheckMultiSig asks it for a table of keys and a table
  of signatures. The first argument is the linked descriptor of the element
  type.

  Checked claims:
  * Each linked descriptor states the size that the contract uses.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The element types that the signature hash and OP_CHECKMULTISIG allocate. -/
inductive GoElement where
  /-- One byte of a script. -/
  | byte
  /-- A slice of bytes. -/
  | bytes
  /-- A pointer to a transaction input. -/
  | inputPointer
  /-- A pointer to a transaction output. -/
  | outputPointer
  /-- A transaction input. -/
  | input
  /-- A transaction output. -/
  | output
  /-- A byte slice, for a key. -/
  | slice
  /-- A pointer to the record of a signature. -/
  | parsedPointer

namespace GoElement

/-- The linked descriptor. -/
def base : GoElement → Word
  | byte => btcdAMD64ByteTypeBase
  | bytes => btcdAMD64ByteSliceTypeBase
  | inputPointer => btcdAMD64TxInPointerTypeBase
  | outputPointer => btcdAMD64TxOutPointerTypeBase
  | input => btcdAMD64TxInTypeBase
  | output => btcdAMD64TxOutTypeBase
  | slice => btcdAMD64ByteSliceTypeBase
  | parsedPointer => btcdAMD64ParsedSigPointerTypeBase

/-- The bytes of the descriptor. -/
def image : GoElement → Array (BitVec 8)
  | byte => btcdAMD64ByteType
  | bytes => btcdAMD64ByteSliceType
  | inputPointer => btcdAMD64TxInPointerType
  | outputPointer => btcdAMD64TxOutPointerType
  | input => btcdAMD64TxInType
  | output => btcdAMD64TxOutType
  | slice => btcdAMD64ByteSliceType
  | parsedPointer => btcdAMD64ParsedSigPointerType

/-- The size of one element. -/
def width : GoElement → Nat
  | byte => 1
  | bytes => 24
  | inputPointer => 8
  | outputPointer => 8
  | input => 96
  | output => 32
  | slice => 24
  | parsedPointer => 8

/-- The first word of the descriptor is the size of the type. -/
theorem size_eq (k : GoElement) :
    readLE (BtcLean.Impl.Btcd.RiscV.Text.text k.base k.image) k.base 8 = word k.width := by
  cases k <;> decide +kernel

end GoElement

end BtcLean.Impl.ISA.X86
