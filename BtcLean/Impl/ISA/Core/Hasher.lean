import BtcLean.Impl.ISA.Core.ShortHashState

/-!
  # Core's hash classes behind the hash opcodes

  EvalScript uses three classes, for SHA-256, RIPEMD-160 and SHA-1. Each one
  has a constructor, Write and Finalize.

  Checked claims:
  * Every digest has the length that the handler requests.
  * Writes elsewhere keep the message of a receiver.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory)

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

end BtcLean.Impl.ISA.Core
