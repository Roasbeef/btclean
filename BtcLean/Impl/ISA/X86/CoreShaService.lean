import BtcLean.Impl.ISA.CoreCompactImages
import BtcLean.Impl.ISA.CoreWriterImages
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.X86.CheckedBlock

/-!
  # The linked hash functions called by SignatureHash

  SignatureHash calls six linked x86-64 functions. Each has its own
  entry and its own bytes.

  Checked claims:
  * The six entries have distinct linked addresses, so the program
    counter selects one service.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages

/-- The six linked functions reached from SignatureHash. -/
inductive Service where
  /-- CSHA256::CSHA256. -/
  | construct
  /-- CSHA256::Write. -/
  | write
  /-- CSHA256::Finalize. -/
  | finalize
  /-- CSHA256::Reset. -/
  | reset
  /-- WriteCompactSize for a HashWriter. -/
  | count
  /-- SerializeMany for the amount and script of one output. -/
  | output
  deriving DecidableEq

/-- The linked entry of each service. -/
def Service.base : Service → Word
  | .construct => coreAMD64Sha256CtorBase
  | .write => coreAMD64Sha256WriteBase
  | .finalize => coreAMD64Sha256FinalizeBase
  | .reset => coreAMD64Sha256ResetBase
  | .count => coreAMD64WriteCompactSizeBase
  | .output => coreAMD64OutputWriterBase

/-- The linked bytes of each service. -/
def Service.code : Service → Array (BitVec 8)
  | .construct => coreAMD64Sha256Ctor
  | .write => coreAMD64Sha256Write
  | .finalize => coreAMD64Sha256Finalize
  | .reset => coreAMD64Sha256Reset
  | .count => coreAMD64WriteCompactSize
  | .output => coreAMD64OutputWriter

/-- The entry address identifies the service. -/
theorem Service.base_inj {a b : Service} (h : a.base = b.base) : a = b := by
  revert h
  cases a <;> cases b <;> decide

end BtcLean.Impl.ISA.X86.CoreSha
