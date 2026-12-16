import SailExecuteKeyCompareWitness
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualDecision

/-!
  # The RV64 equality result and verification images

  Limit the result and verification paths to their handlers,
  stack helpers and runtime trampolines. Runtime bodies remain
  explicit service boundaries.

  Checked claims:
  * Each client instruction lies in one certified interval.
  * The pinned equality code supplies their live mappings.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram)
open EngineWitness.KeyHash (EqualCode)

set_option maxRecDepth 65536

variable {m : Memory}

/-- These handlers, stack helpers and trampolines supply the
instructions that publish and check the equality result. -/
inductive BooleanImages : Word → Array (BitVec 8) → Prop where
  | equal : BooleanImages btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual
  | handler : BooleanImages btcdRV64OpcodeEqualVerifyBase btcdRV64OpcodeEqualVerify
  | verify : BooleanImages btcdRV64AbstractVerifyBase btcdRV64AbstractVerify
  | pop : BooleanImages btcdRV64PopBoolBase btcdRV64PopBool
  | nip : BooleanImages btcdRV64NipNBase btcdRV64NipN
  | allocate : BooleanImages btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline
  | concat : BooleanImages btcdRV64ConcatString2TrampolineBase btcdRV64ConcatString2Trampoline
  | convert : BooleanImages btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline

/-- Only the checked equality result and its wrappers may supply instructions. -/
abbrev booleanPolicy : Permissions := withinImages ram BooleanImages

/-- Each fetch stays inside one of the authorized image spans. -/
theorem booleanClosed : ClosedImages BooleanImages := by
  intro a code part
  cases part
  all_goals first
    | exact .inr (by decide +kernel)
    | left; intro b bytes member; cases member <;> decide +kernel

/-- Every authorized image agrees with Sail at every decodable halfword. -/
theorem booleanFetches {a : Word} {code : Array (BitVec 8)} (member : BooleanImages a code) :
    ∃ fuel, everyHalfword code 0 fuel = true := by
  cases member with
  | equal => exact compareFetches .equal
  | handler => exact compareFetches .handler
  | verify => exact ⟨btcdRV64AbstractVerify.size / 2, by decide +kernel⟩
  | pop => exact return_fetches .pop
  | nip => exact return_fetches .nip
  | allocate => exact execute_fetches .newJump
  | concat => exact ⟨btcdRV64ConcatString2Trampoline.size / 2, by decide +kernel⟩
  | convert => exact return_fetches .jump

/-- The equality verifier retains all its checked executable mappings. -/
theorem booleanLoaded (code : EqualCode m) : Loaded ram BooleanImages m := by
  intro a bytes member
  have cert := booleanFetches member
  cases member with
  | equal => exact ⟨code.equal.2.1, code.equal.1, cert⟩
  | handler => exact ⟨code.handler.2.1, code.handler.1, cert⟩
  | verify => exact ⟨code.verify.2.1, code.verify.1, cert⟩
  | pop => exact ⟨code.pop.2.1, code.pop.1, cert⟩
  | nip => exact ⟨code.nip.2.1, code.nip.1, cert⟩
  | allocate => exact ⟨code.allocateJump.2.1, code.allocateJump.1, cert⟩
  | concat => exact ⟨code.concatJump.2.1, code.concatJump.1, cert⟩
  | convert => exact ⟨code.convJump.2.1, code.convJump.1, cert⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.booleanClosed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.booleanFetches
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.booleanLoaded

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
