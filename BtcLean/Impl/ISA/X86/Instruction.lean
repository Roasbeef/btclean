import BtcLean.Impl.ISA.X86.Operand

/-!
  # Operations in the linked x86-64 symbols

  A true width bit selects a quadword, false a doubleword. Arithmetic
  arguments are in destination-first order. The branch displacement is
  relative to the address following the complete instruction.
-/

namespace BtcLean.Impl.ISA.X86

/-- The long-mode fragment used by the pinned finality and tokenizer symbols. -/
inductive Instruction where
  | nop
  | endbr64
  | mov (wide : Bool) (dst src : Operand)
  | storeByte (dst : Operand) (src : Nat)
  | movzx (bytes dst : Nat) (src : Operand)
  | movups (dst : Operand) (src : Nat)
  | push (src : Nat)
  | pop (dst : Nat)
  | movsxd (dst : Nat) (src : Operand)
  | lea (wide : Bool) (dst : Nat) (src : Operand)
  | testByte (a : Operand) (reg : Nat)
  | test (wide : Bool) (a b : Operand)
  | cmp (wide : Bool) (a b : Operand)
  | bt (reg bit : Nat)
  | cmovb (dst : Nat) (src : Operand)
  | add (wide : Bool) (dst src : Operand)
  | sub (wide : Bool) (dst src : Operand)
  | xor (wide : Bool) (dst src : Operand)
  | band (wide : Bool) (dst src : Operand)
  | neg (wide : Bool) (dst : Operand)
  | shl (dst : Operand) (count : Nat)
  | sar (dst : Operand) (count : Nat)
  | shr (dst : Operand) (count : Nat)
  | inc (wide : Bool) (dst : Operand)
  | dec (wide : Bool) (dst : Operand)
  | jcc (condition : Nat) (disp : Int)
  | jmp (disp : Int)
  | call (disp : Int)
  | ret
  deriving DecidableEq, Repr, Lean.ToExpr

end BtcLean.Impl.ISA.X86
