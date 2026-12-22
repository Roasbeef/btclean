import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanFields
import BtcLean.Impl.ISA.RV64.VerifyVectorBooleanFilled

/-!
  # The saved length and operation after comparison

  Checked claims:
  * The result stores preserve the interpreter slots used at the branch.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The two remaining slots still determine the stack end, and
the saved opcode still selects EQUALVERIFY. -/
theorem Filled.vectorFields {ctx : LoopFrame}
    (run : Filled hash signature key ptr address array s t)
    (pair : VectorAfterPair hash signature key ptr address array s ctx) :
    readLE t.mem (sp + 64) 8 = headers 4 + 48 ∧
    readLE t.mem (child sp + 204) 4 = 136 := by
  obtain ⟨⟨_, ready, _⟩, _, _, _, _, _, _, _, _, mem⟩ := run
  obtain ⟨_, _, _, code, _, state⟩ := pair
  have finish := state.store.header.2.1
  rw [ready.1] at finish
  rw [mem]
  exact ⟨(filledBoolean_read _ _ (away (by decide)) (away (by decide))
    (away (by decide))).trans finish, (filledBoolean_read _ _ (away (by decide))
    (away (by decide)) (away (by decide))).trans code⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
