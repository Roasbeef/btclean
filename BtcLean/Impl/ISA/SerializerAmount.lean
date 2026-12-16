import BtcLean.Impl.ISA.SerializerWord

/-!
  # Amount bytes at the SHA writer

  Checked claims:
  * Reading an eight-byte amount from memory gives the independent
    64-bit wire encoding, even at an unaligned address.
-/

namespace BtcLean.Impl.ISA.SerializerWord

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The eight consecutive bytes that hold the measured amount are
the little-endian encoding of that value. -/
theorem read64 {m : Memory} {src : Word} {v : UInt64}
    (same : readLE m src 8 = v.toBitVec) :
    ShaReply.argument m src 8 = Codec.encode v := by
  change [UInt8.ofBitVec (m (src + word 0)), UInt8.ofBitVec (m (src + word 1)),
    UInt8.ofBitVec (m (src + word 2)), UInt8.ofBitVec (m (src + word 3)),
    UInt8.ofBitVec (m (src + word 4)), UInt8.ofBitVec (m (src + word 5)),
    UInt8.ofBitVec (m (src + word 6)), UInt8.ofBitVec (m (src + word 7))] =
    encodeBitVecLE 8 v.toBitVec
  rw [← same]
  simp only [encodeBitVecLE, List.cons.injEq, and_true, word, readLE]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply congrArg UInt8.ofBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp

end BtcLean.Impl.ISA.SerializerWord
