import BtcLean.Impl.ISA.RV64.VerifyKeyHashCallerReads
import BtcLean.Impl.ISA.RV64.VerifyVectorInverse

/-!
  # The outer frame across digest replacement

  Checked claims:
  * The stack stores preserve caller words outside the interpreter frame.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

open VerifySequenceFixture (kept)
variable {signature key : List UInt8} {ptr address array fresh : Word} {t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a out : State}
open BtcLean.Impl.ISA.SpendImages

/-- Releasing the copied key and installing the digest preserve
the interpreter and verifier frames, including the stack guard. -/
theorem VectorStacked.caller (run : VectorStacked ptr address array fresh signature key out t) :
    PreservesCaller out.mem t.mem := by
  intro a fit low gap
  exact run.read (kept fit) (callerAway fit low gap (by decide))
    (callerAway fit low gap (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
