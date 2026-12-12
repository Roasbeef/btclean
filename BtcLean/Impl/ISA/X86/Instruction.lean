import BtcLean.Impl.ISA.X86.Operand

/-!
  # Integer and control operations in the linked x86-64 finality symbols

  A true width bit selects a quadword, false a doubleword. Arithmetic
  arguments are in destination-first order. The branch displacement is
  relative to the address following the complete instruction.
-/

namespace BtcLean.Impl.ISA.X86

/-- The long-mode fragment used by the two pinned finality symbols. -/
inductive Instruction where
  | nop
  | endbr64
  | mov (wide : Bool) (dst src : Operand)
  | movsxd (dst : Nat) (src : Operand)
  | lea (dst : Nat) (src : Operand)
  | test (wide : Bool) (a b : Operand)
  | cmp (wide : Bool) (a b : Operand)
  | bt (reg bit : Nat)
  | cmovb (dst : Nat) (src : Operand)
  | add (wide : Bool) (dst src : Operand)
  | sub (wide : Bool) (dst src : Operand)
  | xor (wide : Bool) (dst src : Operand)
  | shr (dst : Operand) (count : Nat)
  | inc (wide : Bool) (dst : Operand)
  | jcc (condition : Nat) (disp : Int)
  | jmp (disp : Int)
  | call (disp : Int)
  | ret
  deriving DecidableEq, Repr, Lean.ToExpr

end BtcLean.Impl.ISA.X86
