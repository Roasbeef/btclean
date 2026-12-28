import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Part

/-!
  # The parts of calcNextRequiredDifficulty in btcd on RV64

  The function has 1728 bytes. Each part ends behind a call, a jump or a
  return.

  Checked claims:
  * `next_parts`: the parts are loaded with the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The bytes of the results without a new target. -/
def nextEarlyBytes : Array (BitVec 8) := bytes! btcdRV64NextDifficulty 0 348

/-- The bytes of the duration of the last period. -/
def nextSpanBytes : Array (BitVec 8) := bytes! btcdRV64NextDifficulty 348 514

/-- The bytes of the product. -/
def nextProductBytes : Array (BitVec 8) := bytes! btcdRV64NextDifficulty 514 632

/-- The bytes of the quotient. -/
def nextQuotientBytes : Array (BitVec 8) := bytes! btcdRV64NextDifficulty 632 730

/-- The bytes of the limit and the encoding. -/
def nextLimitBytes : Array (BitVec 8) := bytes! btcdRV64NextDifficulty 730 946

/-- The bytes of the first log line. -/
def nextHeightBytes : Array (BitVec 8) := bytes! btcdRV64NextDifficulty 946 1094

/-- The bytes of the second log line. -/
def nextOldBytes : Array (BitVec 8) := bytes! btcdRV64NextDifficulty 1094 1256

/-- The bytes of the third log line. -/
def nextNewBytes : Array (BitVec 8) := bytes! btcdRV64NextDifficulty 1256 1398

/-- The bytes of the last log line. -/
def nextTimesBytes : Array (BitVec 8) := bytes! btcdRV64NextDifficulty 1398 1640

/-- The bytes of the paths for special networks. -/
def nextRestBytes : Array (BitVec 8) := bytes! btcdRV64NextDifficulty 1640 1728

/-- The parts of calcNextRequiredDifficulty. -/
inductive NextPart where
  /-- It has the results without a new target. -/
  | early
  /-- It has the duration of the last period. -/
  | span
  /-- It has the product. -/
  | product
  /-- It has the quotient. -/
  | quotient
  /-- It has the limit and the encoding. -/
  | limit
  /-- It has the first log line. -/
  | height
  /-- It has the second log line. -/
  | old
  /-- It has the third log line. -/
  | new
  /-- It has the last log line. -/
  | times
  /-- It has the paths for special networks. -/
  | rest

/-- The image of each part. -/
def NextPart.image : NextPart → CodeImage
  | .early => ⟨0x2ebb60#64, nextEarlyBytes⟩
  | .span => ⟨0x2ebcbc#64, nextSpanBytes⟩
  | .product => ⟨0x2ebd62#64, nextProductBytes⟩
  | .quotient => ⟨0x2ebdd8#64, nextQuotientBytes⟩
  | .limit => ⟨0x2ebe3a#64, nextLimitBytes⟩
  | .height => ⟨0x2ebf12#64, nextHeightBytes⟩
  | .old => ⟨0x2ebfa6#64, nextOldBytes⟩
  | .new => ⟨0x2ec048#64, nextNewBytes⟩
  | .times => ⟨0x2ec0d6#64, nextTimesBytes⟩
  | .rest => ⟨0x2ec1c8#64, nextRestBytes⟩

set_option maxRecDepth 65536 in
/-- The parts are loaded with the function. -/
theorem next_parts {p : Permissions} {m : Memory} (code : Linked p BtcdHeaderRV64.image m) :
    Linked p NextPart.image m := fun k => by
  have whole := code .nextDifficulty
  cases k
  · exact loaded_part whole 0 rfl rfl rfl (by decide)
  · exact loaded_part whole 348 rfl rfl rfl (by decide)
  · exact loaded_part whole 514 rfl rfl rfl (by decide)
  · exact loaded_part whole 632 rfl rfl rfl (by decide)
  · exact loaded_part whole 730 rfl rfl rfl (by decide)
  · exact loaded_part whole 946 rfl rfl rfl (by decide)
  · exact loaded_part whole 1094 rfl rfl rfl (by decide)
  · exact loaded_part whole 1256 rfl rfl rfl (by decide)
  · exact loaded_part whole 1398 rfl rfl rfl (by decide)
  · exact loaded_part whole 1640 rfl rfl rfl (by decide)

end BtcLean.Impl.ISA.RV64.Chain
