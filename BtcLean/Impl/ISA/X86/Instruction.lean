import BtcLean.Impl.ISA.X86.Operand

/-!
  # Operations in the linked x86-64 symbols

  A true width bit selects a quadword, false a doubleword. Arithmetic
  arguments are in destination-first order. The branch displacement is
  relative to the address following the complete instruction. MOVUPS loads
  and MOVDQU loads share the same unaligned 128-bit transfer. MOVDQA
  requires an aligned RIP-relative, stack or frame memory source. MOVQ can
  load an integer register into XMM or store its low word to the stack.
  PUNPCKLQDQ interleaves the low 64 bits of two XMM registers.
-/

namespace BtcLean.Impl.ISA.X86

/-- The long-mode fragment used by the pinned finality and Script symbols. -/
inductive Instruction where
  | nop
  | endbr64
  | mov (wide : Bool) (dst src : Operand)
  | storeWord (dst : Operand) (src : Nat)
  | storeByte (dst : Operand) (src : Nat)
  | storeImmByte (dst : Operand) (value : BitVec 8)
  | movzx (bytes dst : Nat) (src : Operand)
  | movdqu (dst : Nat) (src : Operand)
  | movups (dst : Operand) (src : Nat)
  | movaps (dst : Operand) (src : Nat)
  | clearXmm (dst : Nat)
  | movq (dst src : Nat)
  | punpcklqdq (dst src : Nat)
  | push (src : Nat)
  | pop (dst : Nat)
  | movsxd (dst : Nat) (src : Operand)
  | lea (wide : Bool) (dst : Nat) (src : Operand)
  | testWord (left right : Nat)
  | testByte (a : Operand) (reg : Nat)
  | cmpWord (a : Operand) (imm : BitVec 16)
  | cmpByte (src : Operand) (imm : BitVec 8)
  | testRegMask (src : Nat) (high : Bool) (mask : BitVec 8)
  | testMask (a : Operand) (mask : BitVec 8)
  | test (wide : Bool) (a b : Operand)
  | setcc (condition : Nat) (dst : Operand)
  | orByte (dst src : Nat)
  | bor (wide : Bool) (dst src : Nat)
  | borImm (wide : Bool) (dst : Nat) (imm : BitVec 64)
  | cmp (wide : Bool) (a b : Operand)
  | bt (reg bit : Nat)
  | cmov (condition dst : Nat) (src : Operand)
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
  | imul (dst src : Nat)
  | jmpMem (target : Operand)
  | jmpReg (target : Nat)
  | jcc (condition : Nat) (disp : Int)
  | jmp (disp : Int)
  | call (disp : Int)
  | ret
  | repStosq
  | movdqaRip (dst : Nat) (disp : BitVec 64)
  | btReg (base index : Nat)
  | pushFrame (disp : BitVec 64)
  | shrOne32 (dst : Nat)
  | cmova32 (dst src : Nat)
  | movdqaStack (dst : Nat) (disp : BitVec 64)
  | cmpByteReg (left : Operand) (right : Nat)
  | shlCl (dst : Nat)
  | callTable
  | shrEcx3
  | repMovsq
  | pushRbx (disp : BitVec 64)
  | callRcx
  | callReg (target : Nat)
  | movqStack (src : Nat) (disp : BitVec 64)
  | imulR12d (imm : BitVec 32)
  | shrEdx19
  -- The two compact integer copies mask DL and SIL respectively.
  | andByte4 (sil : Bool)
  -- The strict signature gate extracts the top bit of DL.
  | shrDl7
  -- The separator serializer subtracts one from a negated length in EDX.
  | notEdx
  -- The witness code pushes a constant flag for its callee.
  | pushImm (value : BitVec 64)
  -- It reads aligned digest halves from its own frame.
  | movdqaFrame (dst : Nat) (disp : BitVec 64)
  -- It compares a low register byte with a byte in memory.
  | cmpRegByte (left : Nat) (right : Operand)
  -- It clears short inline buffers with doubleword stores.
  | repStosd
  -- It turns a borrow into a mask of ones.
  | sbbSelf (wide : Bool) (dst : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

end BtcLean.Impl.ISA.X86
