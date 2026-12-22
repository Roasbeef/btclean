import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerSignatureCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerReturn

/-!
  # RV64 empty interval in the linked transaction checker

  The signature's two pointers are both zero. The measured equality
  branch therefore skips construction of a nonempty signature vector
  and reaches the same failure return as an unsupported public key.

  Checked claims:
  * After the two header reads the checker clears its temporary and
    follows the zero-length branch without a signature allocation.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept access imageIndex executable)
open Core.SequencePool (reader)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {address array bits : Word}
  {r q : Nat → Word} {m heap : Memory} {s t u v w b y z out : State}

/-- The two zero pointers lead to the false return block with the
checker frame and its preserved registers intact. -/
theorem checkerNullInterval
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (held : CheckerHeld r q) (header : SignatureHeader m (q 9) 0 0) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 192, q, m⟩ (fun t =>
      t.pc = coreRV64CheckECDSASignatureBase + 106 ∧ CheckerLive r t.regs ∧
      Framed m t.mem deleteFrame 32) := by
  obtain ⟨first, last, lo, hi⟩ := header
  rv_window mapped ex
  refine ⟨hi, lo, ?_⟩
  erw [first, last]
  have top := held.1.1
  rv_stores mapped ex as cleared with [top]
  rv_window cleared ex
  rv_stores cleared ex as reset with [top]
  refine ⟨_, .refl, rfl, held.1, ?_⟩
  iterate 3
    apply Framed.write
    · decide
  exact clearSignature_frame m

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
