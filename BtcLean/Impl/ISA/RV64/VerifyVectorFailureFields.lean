import BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureFields
import BtcLean.Impl.ISA.RV64.VerifyVectorEqualPairStack

/-!
  # The comparison failure slots with a nullable prefix

  Checked claims:
  * The branch preserves the caller slots and reusable reader.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.SequencePool (reader)
variable {hash signature key : List UInt8} {ptr address array : Word} {t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Neither publishing the result nor testing it changes the
alternate stack cursors or the temporary reader. -/
theorem Decided.vectorFields {ctx : LoopFrame}
    (run : Decided hash signature key ptr address array s t)
    (pair : VectorAfterPair hash signature key ptr address array s ctx) :
    readLE t.mem (child sp + 336) 8 = 0 ∧ readLE t.mem (child sp + 344) 8 = 0 ∧
    Core.Output.Header t.mem (child sp + 312) (reader 20) (reader 20) (reader 20 + 20) := by
  obtain ⟨_, _, _, _, vec, state⟩ := pair
  obtain ⟨_, _, _, _, _, first, last, _⟩ := state.control
  have stored : ∀ i n : Nat, i + n ≤ 40 →
      readLE t.mem (child sp + 312 + word i) n =
        readLE s.mem (child sp + 312 + word i) n := by
    intro i n hi
    apply run.read
    all_goals exact (show DisjointRead _ _ (child sp + 312) 40 from away (by decide)).field i n hi
  exact ⟨(stored 24 8 (by decide)).trans first, (stored 32 8 (by decide)).trans last,
    vec.after fun i hi => stored i 8 (by omega)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
