import BtcLean.Impl.ISA.CoreCompactImages
import BtcLean.Impl.ISA.CoreWriterImages
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.RV64.Block

/-!
  # The functions called by RV64 SignatureHash

  SignatureHash calls six linked hash functions and the C library's
  memcpy and memset. The last two are entered through their PLT stubs.

  Checked claims:
  * The eight entries have distinct linked addresses, so the program
    counter selects one service.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages

/-- The eight functions reached from SignatureHash. -/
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
  /-- memcpy through its PLT stub. -/
  | copy
  /-- memset through its PLT stub. -/
  | fill
  deriving DecidableEq

/-- The linked entry of each service. -/
def Service.base : Service → Word
  | .construct => coreRV64Sha256CtorBase
  | .write => coreRV64Sha256WriteBase
  | .finalize => coreRV64Sha256FinalizeBase
  | .reset => coreRV64Sha256ResetBase
  | .count => coreRV64WriteCompactSizeBase
  | .output => coreRV64OutputWriterBase
  | .copy => coreRV64MemcpyPLTBase
  | .fill => coreRV64MemsetPLTBase

/-- The linked bytes at each entry. For the C library these are the
stubs that jump to the loaded function. -/
def Service.code : Service → Array (BitVec 8)
  | .construct => coreRV64Sha256Ctor
  | .write => coreRV64Sha256Write
  | .finalize => coreRV64Sha256Finalize
  | .reset => coreRV64Sha256Reset
  | .count => coreRV64WriteCompactSize
  | .output => coreRV64OutputWriter
  | .copy => coreRV64MemcpyPLT
  | .fill => coreRV64MemsetPLT

/-- The entry address identifies the service. -/
theorem Service.base_inj {a b : Service} (h : a.base = b.base) : a = b := by
  revert h
  cases a <;> cases b <;> decide

end BtcLean.Impl.ISA.RV64.CoreSha
