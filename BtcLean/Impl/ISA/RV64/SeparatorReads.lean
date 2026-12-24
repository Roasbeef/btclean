import BtcLean.Impl.ISA.RV64.SeparatorCall

/-!
  # The bytes that RV64 removeOpcodeRaw reads

  The routine reads the script, the opcode tables, the stack bound and two
  words of the runtime. A property that all these bytes have is stated once
  here.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (codeApart)

set_option maxRecDepth 32768

/-- Every byte that the call reads outside the stack has this property. -/
structure Reads (K : Word → Prop) (c : Call) (size : Nat) : Prop where
  /-- The script. -/
  script : Span K c.src size
  /-- The stack bound of the goroutine. -/
  guard : Span K (c.thread + 16) 8
  /-- The pointer to the opcode table. -/
  slot : Span K btcdRV64Slot 8
  /-- The opcode table. -/
  records : Span K btcdRV64OpcodesBase (256 * 32)
  /-- The table of success opcodes. -/
  hits : Span K btcdRV64SuccessBase 256
  /-- The write barrier flag. -/
  barrier : Span K btcdRV64Barrier 4
  /-- The descriptor of the byte type. -/
  type : Span K btcdRV64ByteTypeBase btcdRV64ByteType.size

/-- A byte lies outside the stack area of the call: the tokenizer's frame, the
routine's frame and the argument slots. -/
def Call.Off (c : Call) (x : Word) : Prop := 329 ≤ (x - (c.sp - 104)).toNat

/-- A byte that the call leaves to its caller. It lies outside both frames and
the argument slots. The caller's own link slot, between the frame and the
argument slots, is such a byte. -/
def Call.Spared (c : Call) (x : Word) : Prop :=
  296 ≤ (x - (c.sp - 104)).toNat ∧ 25 ≤ (x - (c.sp + 200)).toNat

end BtcLean.Impl.ISA.RV64.Separators
