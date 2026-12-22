import BtcLean.Impl.ISA.RV64.VerifyKeyHashRest
import BtcLean.Impl.ISA.RV64.VerifyVectorLive

/-!
  # Recovering the unread suffix

  Checked claims:
  * The hash calls leave the bytes for the commitment, EQUALVERIFY and CHECKSIG intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The next token after the linked HASH160 handler is still the
original 20-byte hash push followed by EQUALVERIFY and CHECKSIG. -/
theorem VectorHandlerHistory.rest
    (run : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    Core.ScriptRange out.mem (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172])) := by
  obtain ⟨_, origin, _, frame, _⟩ := run
  apply origin.rest.after
  intro i hi
  have bound : i < 23 := by simpa [size] using hi
  exact frame.byte (away (by decide)) (away (by decide)) bound

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
