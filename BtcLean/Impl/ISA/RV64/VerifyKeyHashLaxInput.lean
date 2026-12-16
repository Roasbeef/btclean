import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortFirst

/-!
  # Live suffixes of the RV64 lax signature parser

  Checked claims:
  * Advancing within the checker’s shortened signature preserves the exact suffix.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

/-- The cursor points at the unconsumed bytes of the shortened signature.
The total omits the final method byte of the original push. -/
structure Input (m : Memory) (n i : Nat) (xs : List UInt8) : Prop where
  /-- The shortened operand fits its bounded original push. -/
  bound : n < 520
  /-- No unmeasured input follows the suffix. -/
  whole : i + xs.length = n
  /-- All remaining bytes are present at the reached index. -/
  bytes : Core.ScriptRange m (signatureBuffer + word i) (signatureBuffer + word n) xs

/-- A nonempty suffix gives an allowed byte read at its cursor. -/
theorem Input.access (h : Input m n i (tag :: xs)) :
    DataAccess permissions.readable (signatureBuffer + word i) 1 := by
  have := h.whole
  have := h.bound
  apply pairAccess
  simp [signatureBuffer, word]
  omega

/-- Advancing by a checked byte count retains the suffix in the same buffer. -/
theorem Input.drop (h : Input m n i xs) (fit : k ≤ xs.length) :
    Input m n (i + k) (xs.drop k) := by
  refine ⟨h.bound, ?_, ?_⟩
  · rw [List.length_drop, ← h.whole]
    omega
  have sub := h.bytes.drop fit
  rw [BitVec.add_assoc, show word i + word k = word (i + k) from
      (BitVec.ofNat_add ..).symm] at sub
  exact sub

/-- The next index consumes exactly the leading byte. -/
theorem Input.next (h : Input m n i (tag :: xs)) : Input m n (i + 1) xs :=
  h.drop (k := 1) (by simp)

/-- A nonempty suffix excludes equality of the offset and total words. -/
theorem Input.live (h : Input m n i (tag :: xs)) : ¬(word i == word n) = true := by
  intro eq
  have val := congrArg BitVec.toNat (beq_iff_eq.mp eq)
  have := h.bound
  have step := h.whole
  simp [word] at val
  simp only [List.length_cons] at step
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
