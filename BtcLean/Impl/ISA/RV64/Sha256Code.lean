import BtcLean.Impl.ISA.RV64.DigestBlocks

/-!
  # The code of btcd's OP_SHA256 and OP_HASH256 on RV64

  Both functions copy the digest twice inside the frame and then to the array.
  They have the same offsets.

  Checked claims:
  * Both functions have the shape of a hash opcode.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions}

/-- The numbers of both functions. -/
def shaLayout : DigestLayout := ⟨176, 32, 64, 86, 98, 342, 484⟩

/-- The code of OP_SHA256. -/
theorem sha256_code (run : TextAccess p btcdRV64OpSha256Base btcdRV64OpSha256.size) :
    DigestCode p btcdRV64OpSha256Base btcdRV64OpSha256 shaLayout btcdRV64Bytes32TypeBase
      btcdRV64Sha256TrampolineBase := by
  digest_wide btcdRV64OpSha256 btcdRV64OpSha256Base

/-- The code of OP_HASH256. -/
theorem hash256_code (run : TextAccess p btcdRV64OpHash256Base btcdRV64OpHash256.size) :
    DigestCode p btcdRV64OpHash256Base btcdRV64OpHash256 shaLayout btcdRV64Bytes32TypeBase
      btcdRV64DoubleHashHBase := by
  digest_wide btcdRV64OpHash256 btcdRV64OpHash256Base

end BtcLean.Impl.ISA.RV64.Digest
