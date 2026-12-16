import BtcLean.Impl.ISA.Spend.LegacySignedHandlerX86
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchPublished

/-!
  # The signed x86-64 result reaches the final Step test

  Checked claims:
  * The last allocation and byte store use the original handler.
  * Its checked stack update and three returns reach Step with
    the sole active stack item backed by that very byte.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Script X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

/-- Every allocator reply continues through the actual one-byte store,
publication and three checked returns at the selected script's end. -/
def SignedPlacedThrough (next : X86.State → Prop) : Prop :=
  let input := signedSingle.input
  let sig := input.scriptSig.code.val
  let h := signedSingle.hash
  let m := verifierMemory signedSingle.tx.body 2 input sig h
  SignedTrueThrough fun t _ g => ∃ a y f z,
    DispatchHandler a t signedSingle.signature ∧ TrueReady a g y ∧ AcceptedKept t.mem y.mem ∧
      TrueStep m 2 sig h a y f z ∧ next z

/-- The signed third input leaves a true one-byte item at the
last Step. All earlier private stack choices remain independent. -/
theorem signedSingle_placed : SignedPlacedThrough (fun _ => True) := by
  have valid := (List.getElem?_eq_some_iff.mp signedSingle.selected).choose
  have fit := signedSingle.limits.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ok := (verifierInstalled valid fit signedSingle.seq signedSingle.size signedSingle.input).1
  apply SignedVerdictThrough.advance signedSingle_handler
  dsimp only
  rintro _ a _ _ call code fixed entered _ ⟨k, request, run⟩
  refine ⟨k, request, fun scratch => ?_⟩
  obtain ⟨g, grant, _⟩ := run scratch
  obtain ⟨y, ready, held⟩ := grant.ready request entered code
  obtain ⟨f, z, step⟩ := ready.publish call code fixed ok signedSingle.size
  exact ⟨g, grant, a, y, f, z, entered, ready, held, step, trivial⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
