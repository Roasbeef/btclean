import BtcLean.Impl.ISA.X86.Operand
import BtcLean.Impl.ISA.X86.Wide.Alu
import BtcLean.Impl.ISA.X86.Wide.Lanes
import BtcLean.Impl.ISA.X86.Wide.Real
import BtcLean.Impl.ISA.X86.Wide.Turn

/-!
  # The x86-64 instructions of block validation and cryptography

  The first decoder grew with the Script code. It accepts single encodings of
  many instructions. This instruction type covers the integer instructions of
  long mode by form: the operation, the operand size in bits and the operands.

  A general register has its hardware number. At the size of eight bits the
  numbers 16 to 19 stand for AH, CH, DH and BH. A shift count of `none` is
  the register CL.
-/

namespace BtcLean.Impl.ISA.X86.Wide

/-- An instruction. The size `n` is 8, 16, 32 or 64 bits. -/
inductive Instruction where
  | nop
  | alu (op : Alu) (n : Nat) (dst src : Operand)
  | test (n : Nat) (a b : Operand)
  | not (n : Nat) (dst : Operand)
  | neg (n : Nat) (dst : Operand)
  | inc (n : Nat) (dst : Operand)
  | dec (n : Nat) (dst : Operand)
  | mov (n : Nat) (dst src : Operand)
  /-- Load `m` bits and extend them to `n` bits, by the sign or by zeros. -/
  | extend (signed : Bool) (m n dst : Nat) (src : Operand)
  | lea (n dst : Nat) (src : Operand)
  | setcc (condition : Nat) (dst : Operand)
  | cmov (condition n dst : Nat) (src : Operand)
  /-- The double-size product with RAX in RDX and RAX. -/
  | mul (signed : Bool) (n : Nat) (src : Operand)
  /-- The low half of the product of two operands. -/
  | imul (n dst : Nat) (a b : Operand)
  /-- Divide RDX and RAX. -/
  | div (signed : Bool) (n : Nat) (src : Operand)
  /-- Fill RDX with the sign of RAX. -/
  | signs (n : Nat)
  | turn (op : Turn) (n : Nat) (dst : Operand) (count : Option Nat)
  /-- Shift to the left, or to the right, and fill up from a second register. -/
  | double (left : Bool) (n : Nat) (dst : Operand) (src : Nat) (count : Option Nat)
  | bt (n : Nat) (a index : Operand)
  | bts (n : Nat) (dst index : Operand)
  | btr (n : Nat) (dst index : Operand)
  | btc (n : Nat) (dst index : Operand)
  /-- The number of the lowest bit that is set. -/
  | bsf (n dst : Nat) (src : Operand)
  /-- The number of the highest bit that is set. -/
  | bsr (n dst : Nat) (src : Operand)
  /-- BSF with a prefix that newer processors read as TZCNT. -/
  | tzcnt (n dst : Nat) (src : Operand)
  | bswap (n dst : Nat)
  | xchg (n : Nat) (dst : Operand) (src : Nat)
  | xadd (n : Nat) (dst : Operand) (src : Nat)
  | cmpxchg (n : Nat) (dst : Operand) (src : Nat)
  | push (src : Operand)
  | pop (dst : Nat)
  | leave
  | jcc (condition : Nat) (disp : BitVec 64)
  | jmp (disp : BitVec 64)
  | jump (target : Operand)
  | call (disp : BitVec 64)
  | invoke (target : Operand)
  | ret
  | repStosq
  | repStosd
  | repMovsq
  /-- Move 128 bits. An aligned move needs a multiple of 16 as its address. -/
  | move (aligned : Bool) (dst src : Operand)
  /-- Move 32 or 64 bits between a vector register and memory or a general
  register. A load clears the rest of the vector register. -/
  | load (n dst : Nat) (src : Operand)
  | store (n : Nat) (dst : Operand) (src : Nat)
  /-- Replace the low half of a vector register by the low half of another. -/
  | merge (dst src : Nat)
  /-- Replace the low or the high half of a vector register by a word in
  memory, or by the other half of a register. -/
  | half (high : Bool) (dst : Nat) (src : Operand)
  | storeHalf (high : Bool) (dst : Operand) (src : Nat)
  | lanes (op : Lanes) (dst : Nat) (src : Operand)
  /-- Shift each lane of 32 or 64 bits. -/
  | shiftLanes (left : Bool) (n dst count : Nat)
  /-- Shift a vector register by whole bytes. -/
  | shiftBytes (left : Bool) (dst count : Nat)
  /-- Select four lanes of 32 bits by the pairs of bits of `order`. -/
  | shuffle (dst : Nat) (src : Operand) (order : Nat)
  /-- Select one half of each operand. -/
  | shufpd (dst : Nat) (src : Operand) (order : Nat)
  | real (op : Real) (dst : Nat) (src : Operand)
  /-- Convert a signed integer of `n` bits to a double. -/
  | toReal (n dst : Nat) (src : Operand)
  /-- Convert a double to a signed integer of `n` bits. -/
  | ofReal (n dst : Nat) (src : Operand)
  | compareReal (a : Nat) (b : Operand)
  deriving DecidableEq, Repr, Lean.ToExpr

end BtcLean.Impl.ISA.X86.Wide
