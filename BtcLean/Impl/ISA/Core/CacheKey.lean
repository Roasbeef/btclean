import BtcLean.Impl.ISA.Slices
import BtcLean.Script.Spend.SignatureCache

/-!
  # The length of a CPubKey

  A CPubKey object has no length field. Its size follows from its first byte.

  Checked claims:
  * A valid key has the size that Core computes from the first byte.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (hasKeyLength)

/-- The first byte of a key and the size that Core computes from it. -/
def Announces (tag : UInt8) (size : Word) : Prop :=
  (tag = 2 ∨ tag = 3) ∧ size = 33#64 ∨ (tag = 4 ∨ tag = 6 ∨ tag = 7) ∧ size = 65#64

variable {key : List UInt8} {m : Memory} {a : Word}

/-- A valid key is not empty, and its first byte announces its length. -/
theorem announced (valid : hasKeyLength key = true) :
    ∃ tag rest, key = tag :: rest ∧ Announces tag (word key.length) := by
  cases key with
  | nil => simp [hasKeyLength] at valid
  | cons tag rest =>
    refine ⟨tag, rest, rfl, ?_⟩
    simp only [hasKeyLength, beq_iff_eq] at valid
    rw [List.length_cons, valid]
    unfold Announces
    split
    · next short => exact .inl ⟨short, rfl⟩
    · next short =>
      rw [ite_eq_right short] at valid
      split
      · next long => exact .inr ⟨long, rfl⟩
      · next long =>
        rw [ite_eq_right long] at valid
        omega

/-- The size is the length of the key. -/
theorem announced_size (valid : hasKeyLength key = true) : key.length = 33 ∨ key.length = 65 := by
  cases key with
  | nil => simp [hasKeyLength] at valid
  | cons tag rest =>
    simp only [hasKeyLength, beq_iff_eq] at valid
    rw [List.length_cons]
    split at valid
    · exact .inl valid
    · split at valid
      · exact .inr valid
      · omega

/-- The first byte in memory. -/
theorem announced_byte {tag : UInt8} {rest : List UInt8}
    (at_ : ShaReply.argument m a (word key.length) = key) (first : key = tag :: rest) :
    readLE m a 1 = tag.toBitVec.zeroExtend 64 := by
  have := slice_byte at_ (i := 0) (by simp [first])
  rw [readByte, show m a = tag.toBitVec by
    rw [show a = a + word 0 from (BitVec.add_zero a).symm, this]
    simp [first]]

end BtcLean.Impl.ISA.Core
