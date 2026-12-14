import SailTrace
import BtcLean.Impl.ISA.RV64.ExecutePushLimit
import BtcLean.Impl.ISA.RV64.ExecutePushSpend

/-!
  # The RV64 btcd constructor and push-loop images in Sail

  Execute and its loop are adjacent. All remaining images are
  separated by gaps, so every checked fetch belongs to one image.

  Checked claims:
  * At each halfword accepted by the local decoder, Sail yields
    the same operation and width up to the canonical hint form.
  * The eleven intervals include the twelve relevant symbols.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

/-- Execute and its immediate loop occupy adjacent addresses. A single
image certifies all halfword fetches, including the join. -/
def executeText := btcdRV64Execute ++ btcdRV64ExecuteLoop

/-- The allowed images include the two allocation entry points and
their trampolines. The external replies remain runtime contracts. -/
inductive ExecuteImages : Word → Array (BitVec 8) → Prop where
  | wrapper : ExecuteImages btcdRV64ExecuteBase executeText
  | method : ExecuteImages btcdRV64EngineStepBase btcdRV64EngineStep
  | token : ExecuteImages btcdRV64NextBase btcdRV64Next
  | opcode : ExecuteImages btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
  | dispatch : ExecuteImages btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
  | constructor : ExecuteImages btcdRV64NewEngineBase btcdRV64NewEngine
  | parser : ExecuteImages btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses
  | newJump : ExecuteImages btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline
  | object : ExecuteImages btcdRV64NewObjectBase btcdRV64NewObject
  | sliceJump : ExecuteImages btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline
  | slice : ExecuteImages btcdRV64MakeSliceBase btcdRV64MakeSlice

set_option maxHeartbeats 3000000 in
-- Kernel reduction checks all twelve linked symbols, including dispatchOpcode.
/-- Every decodable halfword in every image agrees with Sail. -/
theorem execute_fetches {a : Word} {code : Array (BitVec 8)}
    (member : ExecuteImages a code) :
    ∃ fuel, everyHalfword code 0 fuel = true := by
  refine ⟨code.size / 2, ?_⟩
  cases member <;> decide +kernel

set_option maxHeartbeats 3000000 in
-- Each pair of image intervals needs a concrete size and endpoint comparison.
/-- The images do not overlap or meet across a fetch. -/
theorem execute_gap : Gapped ExecuteImages := by
  intro a left b right ha hb
  cases ha <;> cases hb
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr (by decide +kernel)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_fetches
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_gap

end BtcLean.Impl.ISA.RV64.SailCheck
