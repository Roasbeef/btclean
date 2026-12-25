import BtcLean.Impl.ISA.ShaReply

/-!
  # The first byte of a witness item

  An annex starts with 0x50. VerifyWitnessProgram reads the first byte of the
  last item from memory and compares it.

  Checked claims:
  * `headByte`: an item starts with 0x50 exactly when it is not empty and its
    first byte in memory is 0x50.
  * `headWord`: the same for the byte read as a zero-extended word.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {ptr : Word} {len : Nat} {bytes : List UInt8}

/-- An item starts with 0x50 if its first byte in memory is 0x50. -/
theorem headByte (data : ShaReply.argument m ptr (word len) = bytes) (small : len < 2 ^ 64) :
    bytes.head? = some 0x50 ↔ 0 < len ∧ (readLE m ptr 1).truncate 8 = 0x50#8 := by
  have value : (word len).toNat = len := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have first : (readLE m ptr 1).truncate 8 = m ptr := by simp [readLE]
  rw [first, ← data]
  rcases len with _ | len
  · simp [ShaReply.argument, word]
  · have get : (ShaReply.argument m ptr (word (len + 1))).head? =
        some (UInt8.ofBitVec (m ptr)) := by
      rw [List.head?_eq_getElem?, ShaReply.argument, List.getElem?_ofFn, dite_eq_left (by omega)]
      simp [word]
    rw [get, Option.some.injEq, ← UInt8.toBitVec_inj]
    simp

/-- The same for the first byte as a zero-extended word. -/
theorem headWord (data : ShaReply.argument m ptr (word len) = bytes) (small : len < 2 ^ 64) :
    bytes.head? = some 0x50 ↔ 0 < len ∧ readLE m ptr 1 = 0x50#64 := by
  rw [headByte data small]
  have one : readLE m ptr 1 = (m ptr).zeroExtend 64 := by simp [readLE]
  rw [one]
  constructor
  · rintro ⟨lt, eq⟩
    refine ⟨lt, ?_⟩
    have : m ptr = 0x50#8 := by simpa using eq
    rw [this]
    rfl
  · rintro ⟨lt, eq⟩
    refine ⟨lt, ?_⟩
    have : m ptr = 0x50#8 := by
      have := congrArg (BitVec.truncate 8) eq
      simpa using this
    simp [this]

end BtcLean.Impl.ISA.Core
