import BtcLean.Impl.ISA.ShaStreamStore

/-!
  # SHA-256 writer effect

  This is a model of the writer primitive. The client proof must supply
  the real receiver, input slice, permissions and call. The model reads
  only the active part of the buffer and leaves unused bytes alone.

  Checked claims:
  * A write updates the stream using the measured input and old state.
  * Every read disjoint from the 120-byte receiver keeps its value.
  * The measured final digest agrees with hashing the concatenated bytes.
-/

namespace BtcLean.Impl.ISA.ShaStream

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap : Memory} {ptr src len base : Word} {bytes input : List UInt8} {size : Nat}

/-- Compress all complete blocks formed by the pending prefix and incoming slice. -/
def write (m : Memory) (ptr src len : Word) : Memory :=
  let next := buffered m ptr ++ ShaReply.argument m src len
  publish m ptr (Sha256.absorb (words m ptr) next) (Sha256.pending next)
    (readLE m (ptr + 104) 8 + len)

/-- Every read outside the digest retains its original value after a write. -/
theorem write_frame (m : Memory) (ptr src len : Word) :
    Framed m (write m ptr src len) ptr 120 :=
  publish_frame _ _ _ _ _ (Sha256.pending_lt _)

/-- The measured input extends the represented stream whenever the total byte count fits. -/
theorem At.write (prior : At m ptr bytes) (fits : bytes.length + input.length < 2 ^ 64)
    (actual : ShaReply.argument m src len = input) :
    At (write m ptr src len) ptr (bytes ++ input) := by
  have length := congrArg List.length actual
  simp only [ShaReply.argument, List.length_ofFn] at length
  have total : readLE m (ptr + 104) 8 + len = word (bytes ++ input).length := by
    rw [prior.total, List.length_append, word, word, BitVec.ofNat_add, ← length]
    simp
  rw [ShaStream.write, prior.buffered, prior.words, actual, total,
    ← Sha256.running_append, ← Sha256.pending_append]
  exact publish_at _ _ _ (by rwa [List.length_append]) prior.variant

/-- The final digest after a write is the hash of the full concatenation. -/
theorem At.finish_write (prior : At m ptr bytes) (fits : bytes.length + input.length < 2 ^ 64)
    (actual : ShaReply.argument m src len = input) :
    ShaStream.finish (ShaStream.write m ptr src len) ptr = Sha256.sha256 (bytes ++ input) :=
  (prior.write fits actual).finish

end BtcLean.Impl.ISA.ShaStream
