import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.Spend.ScriptSeparators
import BtcLean.Impl.ISA.X86.GoCopies
import BtcLean.Impl.ISA.X86.GoOpcodes
import BtcLean.Impl.ISA.X86.GoSlices

/-!
  # The inputs of removeOpcodeRaw on x86-64

  The routine calls the tokenizer, makeslice and memmove. It reads a script
  that belongs to its caller.
-/

namespace BtcLean.Impl.ISA.X86.Separators

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages

/-- The code, the constants and the runtime calls that the routine needs with
`depth` bytes of stack below its frame. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The addresses are canonical. -/
  user : Canonical p
  /-- The routine itself. -/
  code : Linked p I start (btcdAMD64RemoveOpcodeRawBase, btcdAMD64RemoveOpcodeRaw)
  /-- The tokenizer. -/
  next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next)
  /-- The byte move. -/
  move : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)
  /-- The allocation of a slice. -/
  make : Linked p I start (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice)
  /-- The descriptor of the byte type. -/
  type : Constant p I start (GoElement.byte.base, GoElement.byte.image)
  /-- The opcode tables. -/
  tables : Opcodes p I start
  /-- The runtime moves bytes. -/
  copies : Copies p lib H
  /-- The runtime allocates slices. -/
  slices : ∃ d, 8 + d ≤ depth ∧ Slices p lib H d
  /-- The tokenizer has enough stack. -/
  deep : 120 ≤ depth

end BtcLean.Impl.ISA.X86.Separators
