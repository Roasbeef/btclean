import BtcLean.Crypto.Hash160
import BtcLean.Crypto.Sha1

/-!
  # The hash opcodes on x86-64

  EvalScript has one handler for its five hash opcodes.

  Checked claims:
  * There are two lengths of a digest, 20 and 32 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

/-- The opcodes that hash the top element. -/
inductive HashKind where
  /-- OP_RIPEMD160. -/
  | ripemd160
  /-- OP_SHA1. -/
  | sha1
  /-- OP_SHA256. -/
  | sha256
  /-- OP_HASH160. -/
  | hash160
  /-- OP_HASH256. -/
  | hash256

namespace HashKind

/-- The byte of the opcode. -/
def byte : HashKind → Nat
  | .ripemd160 => 0xa6
  | .sha1 => 0xa7
  | .sha256 => 0xa8
  | .hash160 => 0xa9
  | .hash256 => 0xaa

/-- The bytes of the result. -/
def width : HashKind → Nat
  | .ripemd160 | .sha1 | .hash160 => 20
  | .sha256 | .hash256 => 32

/-- The digest of the opcode. -/
def digest : HashKind → List UInt8 → List UInt8
  | .ripemd160 => Ripemd160.ripemd160
  | .sha1 => Sha1.sha1
  | .sha256 => Sha256.sha256
  | .hash160 => Hash160.hash160
  | .hash256 => Sha256.sha256d

/-- The offset of the code that computes the digest. -/
def place : HashKind → Nat
  | .ripemd160 => 9070
  | .sha1 => 9180
  | .sha256 => 9330
  | .hash160 => 9523
  | .hash256 => 9737

/-- There are two lengths. -/
theorem width_cases (k : HashKind) : k.width = 20 ∨ k.width = 32 := by
  cases k <;> simp [width]

end HashKind

end BtcLean.Impl.ISA.X86.Interpreter
