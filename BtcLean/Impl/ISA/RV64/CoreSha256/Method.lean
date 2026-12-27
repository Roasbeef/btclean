import BtcLean.Impl.ISA.CoreCompactImages
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.CoreWriterImages
import BtcLean.Impl.ISA.Symbolic.CodeImage

/-!
  # The methods of Core's CSHA256 on RV64

  The hash object has a constructor and three methods. Two functions write
  a length and a transaction output to it. Their code is the one of the
  pinned executable.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.ISA.EvalImages

/-- The methods of the hash object and the functions that write to it. -/
inductive Method where
  /-- The constructor. -/
  | construct
  /-- `Write`. -/
  | write
  /-- `Finalize`. -/
  | finalize
  /-- `Reset`. -/
  | reset
  /-- `WriteCompactSize`. -/
  | count
  /-- `SerializeMany` for an amount and a script. -/
  | output

/-- The linked address and code of each function. -/
def image : Method → CodeImage
  | .construct => ⟨coreRV64Sha256CtorBase, coreRV64Sha256Ctor⟩
  | .write => ⟨coreRV64Sha256WriteBase, coreRV64Sha256Write⟩
  | .finalize => ⟨coreRV64Sha256FinalizeBase, coreRV64Sha256Finalize⟩
  | .reset => ⟨coreRV64Sha256ResetBase, coreRV64Sha256Reset⟩
  | .count => ⟨coreRV64WriteCompactSizeBase, coreRV64WriteCompactSize⟩
  | .output => ⟨coreRV64OutputWriterBase, coreRV64OutputWriter⟩

end BtcLean.Impl.ISA.RV64.CoreSha256
