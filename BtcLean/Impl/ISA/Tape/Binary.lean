import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # Operations on two machine words

  The field and the scalar code of secp256k1 consists of few kinds of 64-bit operations. Both
  processors have them, sometimes as a part of a larger instruction.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- An operation on two words. -/
inductive Binary where
  /-- The sum modulo 2^64. -/
  | add
  /-- The difference modulo 2^64. -/
  | sub
  /-- The product modulo 2^64. -/
  | mul
  /-- The upper half of the product without sign. -/
  | high
  /-- The upper half of the product with sign. -/
  | highSigned
  /-- The conjunction. -/
  | and
  /-- The disjunction. -/
  | or
  /-- The exclusive disjunction. -/
  | xor
  /-- The shift to the left by the low six bits of the second word. -/
  | left
  /-- The shift to the right without sign. -/
  | right
  /-- The shift to the right with sign. -/
  | rightSigned
  /-- One if the first word is less than the second, and zero otherwise. -/
  | less
  /-- The same for numbers with sign. -/
  | lessSigned
  /-- One if the words are equal, and zero otherwise. -/
  | equal
  deriving Repr, Inhabited, DecidableEq, Lean.ToExpr

/-- The number one or zero. -/
def bit (b : Bool) : Word := match b with
  | true => 1
  | false => 0

/-- The result of an operation. -/
def Binary.apply : Binary → Word → Word → Word
  | add, x, y => x + y
  | sub, x, y => x - y
  | mul, x, y => x * y
  | high, x, y => BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64)
  | highSigned, x, y => BitVec.ofInt 64 (x.toInt * y.toInt / 2 ^ 64)
  | and, x, y => x &&& y
  | or, x, y => x ||| y
  | xor, x, y => x ^^^ y
  | left, x, y => x <<< (y.toNat % 64)
  | right, x, y => x >>> (y.toNat % 64)
  | rightSigned, x, y => x.sshiftRight (y.toNat % 64)
  | less, x, y => bit (Nat.blt x.toNat y.toNat)
  | lessSigned, x, y => bit (decide (x.toInt < y.toInt))
  | equal, x, y => bit (x == y)

end BtcLean.Impl.ISA.Tape
