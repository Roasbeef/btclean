import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.X86.CoreShaService
import BtcLean.Impl.ISA.X86.CoreShortHashLibrary

/-!
  # The hash opcodes and the classes behind them on x86-64

  EvalScript has one handler for its five hash opcodes. It uses three
  classes, for SHA-256, RIPEMD-160 and SHA-1. Each one has a constructor,
  Write and Finalize.

  Checked claims:
  * Every digest has the length that the handler requests.
  * Writes elsewhere keep the message of a receiver.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core

/-- A hash class. -/
inductive Hasher where
  /-- CSHA256. -/
  | sha256
  /-- CRIPEMD160 or CSHA1. -/
  | short (h : ShortHash)

namespace Hasher

/-- The bytes of a receiver. -/
def size : Hasher → Nat
  | .sha256 => 104
  | .short _ => 96

/-- The bytes of a digest. -/
def width : Hasher → Nat
  | .sha256 => 32
  | .short _ => 20

/-- The digest of a message. -/
def digest : Hasher → List UInt8 → List UInt8
  | .sha256 => Sha256.sha256
  | .short h => h.digest

/-- The linked entry of the constructor. -/
def construct : Hasher → Word
  | .sha256 => CoreSha.Service.construct.base
  | .short h => CoreShortHash.Service.construct.base h

/-- The linked entry of Write. -/
def write : Hasher → Word
  | .sha256 => CoreSha.Service.write.base
  | .short h => CoreShortHash.Service.write.base h

/-- The linked entry of Finalize. -/
def finalize : Hasher → Word
  | .sha256 => CoreSha.Service.finalize.base
  | .short h => CoreShortHash.Service.finalize.base h

/-- The receiver at `ctx` has processed the message. -/
def Holds : Hasher → Memory → Word → List UInt8 → Prop
  | .sha256 => Core.Sha.Buffered
  | .short h => ShortHash.Holds h

/-- A digest fills the result. -/
theorem digest_length (c : Hasher) (msg : List UInt8) : (c.digest msg).length = c.width := by
  cases c with
  | sha256 => exact Sha256.sha256_length msg
  | short h => exact h.digest_length msg

/-- Writes elsewhere keep the message. -/
theorem Holds.changes {c : Hasher} {m heap : Memory} {ctx : Word} {msg : List UInt8}
    {rs : List (Word × Nat)} (held : c.Holds m ctx msg) (keep : Changes rs m heap)
    (gap : Clear rs ctx c.size) : c.Holds heap ctx msg := by
  cases c with
  | sha256 => exact Core.Sha.Buffered.changes held keep gap
  | short h => exact ShortHash.Holds.changes held keep gap

end Hasher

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
