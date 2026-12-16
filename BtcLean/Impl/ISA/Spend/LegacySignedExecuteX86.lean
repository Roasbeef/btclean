import BtcLean.Impl.ISA.Spend.LegacySignedPlacedX86
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchAccept

/-!
  # The public x86-64 Execute return on the signed third input

  Checked claims:
  * Every earlier private stack choice reaches the true pop and
    checked public RET on the same execution.
  * The nil error agrees with the independent Script result.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Script X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

/-- Continue the same signed execution through its public RET.
The accepted postcondition includes the actual backing byte. -/
def SignedExecute : Prop :=
  let f := signedSingle
  let m := verifierMemory f.tx.body 2 f.input f.input.scriptSig.code.val f.hash
  SignedPlacedThrough fun z => ∃ out, VerifierAccepted m z out

/-- On every choice of private stacks, the signed third input
returns a nil interface with the verified byte still equal to one. -/
theorem signedSingle_executeX86 : SignedExecute := by
  have valid := (List.getElem?_eq_some_iff.mp signedSingle.selected).choose
  have fit := signedSingle.limits.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ok := (verifierInstalled valid fit signedSingle.seq signedSingle.size signedSingle.input).1
  apply SignedVerdictThrough.advance signedSingle_placed
  dsimp only
  rintro _ _ _ _ _ _ _ _ _ ⟨k, request, run⟩
  refine ⟨k, request, fun scratch => ?_⟩
  obtain ⟨g, grant, a, y, f, z, entered, ready, held, step, _⟩ := run scratch
  exact ⟨g, grant, a, y, f, z, entered, ready, held, step, step.accept ok signedSingle.seq
    signedSingle.size⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
