import BtcLean.Impl.ISA.ShaStreamWrite

/-!
  # Returning a finalized SHA-256 stream into a separate slice

  This is the memory effect for a Sum call with an empty prefix. The
  caller establishes the receiver, destination, allocation and permissions.

  Checked claims:
  * Every result byte is read back from the destination, in digest order.
  * The update preserves every disjoint read.
  * A second SHA-256 of the measured result agrees with double SHA-256.
-/

namespace BtcLean.Impl.ISA.ShaStream

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {ptr : Word} {bytes : List UInt8}

/-- Write the finalized receiver state to the 32-byte result of Sum. -/
def sum (m : Memory) (ptr dest : Word) : Memory :=
  LegacyBuffer.replace m dest 32 fun i => (finish m ptr)[i.toNat]!.toBitVec

/-- Sum changes no byte outside its 32-byte destination. -/
theorem sum_frame (m : Memory) (ptr dest : Word) : Framed m (sum m ptr dest) dest 32 :=
  LegacyBuffer.replace_frame _ _ _ _

/-- The destination contains each digest byte of the original message. -/
theorem At.sum_byte (state : At m ptr bytes) (dest : Word)
    (j : Nat) (hj : j < (Sha256.sha256 bytes).length) :
    sum m ptr dest (dest + word j) = (Sha256.sha256 bytes)[j].toBitVec := by
  have small : j < 32 := hj.trans_le (Sha256.sha256_length bytes).le
  rw [sum, LegacyBuffer.replace_byte (n := 32) _ j small, state.finish]
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
    getElem!_pos (Sha256.sha256 bytes) j hj]

/-- The entire result can be read as one 32-byte SHA argument. -/
theorem At.sum_read (state : At m ptr bytes) (dest : Word) :
    ShaReply.argument (sum m ptr dest) dest 32 = Sha256.sha256 bytes := by
  exact ShaReply.reads (by rw [Sha256.sha256_length]; rfl)
    (by rw [Sha256.sha256_length]; decide) (state.sum_byte dest)

/-- Hashing the actual returned slice again gives double SHA-256. -/
theorem At.sum_twice (state : At m ptr bytes) (dest : Word) :
    Sha256.sha256 (ShaReply.argument (sum m ptr dest) dest 32) = Sha256.sha256d bytes := by
  rw [state.sum_read, Sha256.sha256d]

end BtcLean.Impl.ISA.ShaStream
