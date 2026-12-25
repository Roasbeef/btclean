import BtcLean.Impl.ISA.ShaStreamWrite

/-!
  # A SHA-256 stream that takes a given list of bytes

  A model of a library function can append bytes to a digest that are not in memory. An
  example is the serialization of a transaction output.

  Checked claims:
  * The stream then holds the old bytes and the new bytes.
  * No byte outside the digest changes.
-/

namespace BtcLean.Impl.ISA.ShaStream

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Append the bytes `input` to the digest at `ptr`. -/
def extend (m : Memory) (ptr : Word) (input : List UInt8) : Memory :=
  let next := buffered m ptr ++ input
  publish m ptr (Sha256.absorb (words m ptr) next) (Sha256.pending next)
    (readLE m (ptr + 104) 8 + word input.length)

variable {m : Memory} {ptr : Word} {bytes input : List UInt8}

/-- Every read outside the digest keeps its value. -/
theorem extend_frame (m : Memory) (ptr : Word) (input : List UInt8) :
    Framed m (extend m ptr input) ptr 120 :=
  publish_frame _ _ _ _ _ (Sha256.pending_lt _)

/-- The stream holds the old bytes and the new bytes. -/
theorem At.extend (prior : At m ptr bytes) (fits : bytes.length + input.length < 2 ^ 64) :
    At (extend m ptr input) ptr (bytes ++ input) := by
  have total : readLE m (ptr + 104) 8 + word input.length = word (bytes ++ input).length := by
    rw [prior.total, List.length_append, word, word, word, BitVec.ofNat_add]
  rw [ShaStream.extend, prior.buffered, prior.words, total, ← Sha256.running_append,
    ← Sha256.pending_append]
  exact publish_at _ _ _ (by rwa [List.length_append]) prior.variant

end BtcLean.Impl.ISA.ShaStream
