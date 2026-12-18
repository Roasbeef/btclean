import SailExecuteKeyBuildWitness
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierRouted

/-!
  # The CHECKSIG handler and both error stubs

  The constructor returns to the same handler that removed both
  operands. The non-nil path can also traverse the allocator
  and error classifier trampolines.

  Checked claims:
  * All three fetched images agree with Sail.
  * A checked segment has a paired path to the same aligned state.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (permissions)
open PushFixture (ram ordinary)
open EngineWitness.KeyHash (RouteCode)

set_option maxRecDepth 65536

variable {m : Memory} {s t : State}

/-- Only the original handler and its two error trampolines may fetch. -/
inductive RouteImages : Word → Array (BitVec 8) → Prop where
  | handler : RouteImages btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig
  | allocate : RouteImages btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline
  | classify : RouteImages btcdRV64ErrorsAsTrampolineBase btcdRV64ErrorsAsTrampoline

/-- Restrict instruction fetch to the three measured images. -/
abbrev routePolicy : Permissions := withinImages ram RouteImages

/-- The original caller permits these instruction and data accesses. -/
theorem routeAllowed : routePolicy.Within permissions :=
  ⟨(images_within ram RouteImages).1, within.2⟩

/-- No supported instruction can straddle two of these images. -/
theorem routeGap : Gapped RouteImages := by
  intro a left b right ha hb
  cases ha <;> cases hb
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr (by decide +kernel)

/-- The reached caller supplies each measured image and its fetch
certificate, including all supported halfwords in CHECKSIG. -/
theorem routeLoaded (code : RouteCode m) : Loaded ram RouteImages m := by
  intro a bytes part
  cases part with
  | handler => exact ⟨code.handler.2.1, code.handler.1, _, checkSigFetches⟩
  | allocate => exact ⟨code.allocJump.2.1, code.allocJump.1,
      btcdRV64NewObjectTrampoline.size / 2, by decide +kernel⟩
  | classify => exact ⟨code.classJump.2.1, code.classJump.1,
      btcdRV64ErrorsAsTrampoline.size / 2, by decide +kernel⟩

/-- Every segment using this restricted fetch policy reaches the same
aligned endpoint under the paired and ordinary semantics. -/
theorem routeStep (code : RouteCode s.mem)
    (path : CheckedTrace routePolicy s t) (even : t.pc.toNat % 2 = 0) :
    CheckedTrace permissions s t ∧ Relation.ReflTransGen (PairedIn ram RouteImages) s t :=
  ⟨path.mono routeAllowed, paired_segment ordinary routeGap (routeLoaded code) path even⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.routeAllowed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.routeGap
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.routeLoaded
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.routeStep

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
