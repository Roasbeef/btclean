import BtcLean.Impl.ISA.ShaReply
import BtcLean.Serialize.Codec

/-!
  # Little-endian words at a writer call

  Checked claims:
  * Reading four bytes as a SHA writer argument agrees with the
    independent unsigned 32-bit wire codec.
-/

namespace BtcLean.Impl.ISA.SerializerWord

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {src : Word}

/-- Four consecutive bytes with the measured low 32 bits are
exactly the wire encoding of that unsigned word. -/
theorem read32 {v : UInt32} (same : (readLE m src 4).truncate 32 = v.toBitVec) :
    ShaReply.argument m src 4 = Codec.encode v := by
  change [UInt8.ofBitVec (m (src + word 0)), UInt8.ofBitVec (m (src + word 1)),
    UInt8.ofBitVec (m (src + word 2)), UInt8.ofBitVec (m (src + word 3))] =
    encodeBitVecLE 4 v.toBitVec
  rw [← same]
  simp only [encodeBitVecLE, List.cons.injEq, and_true, word, readLE]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply congrArg UInt8.ofBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp

end BtcLean.Impl.ISA.SerializerWord
