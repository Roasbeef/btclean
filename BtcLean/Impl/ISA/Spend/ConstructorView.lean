import BtcLean.Impl.ISA.Spend.ConstructorFlags
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierWords

/-!
  # Fields shared by the two btcd constructors

  Both Go targets keep the selected index, flags, transaction header
  and program pointers at the same offsets. These fields survive the
  script switch and stay available to the legacy signature checker.

  Checked claims:
  * The unchanged constructor fields keep their values across execution.
  * The shallow copy addresses the full stripped transaction when the
    original transaction regions are preserved.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open RV64.EngineWitness (window)
open Tokenizer (word)

/-- The initialized engine holds the original flag argument, input index
and transaction header, with neither a witness program nor Taproot state. -/
structure ConstructorView (m heap : Memory) (flags : Script.Flags) (i : Nat) : Prop where
  /-- The entire consensus word is present, including the DER and witness bits. -/
  argument : readLE heap (window 0 + 0) 4 = btcdFlagArgument flags
  /-- The input index is the one passed to NewEngine. -/
  index : readLE heap (window 0 + 72) 8 = word i
  /-- The shallow transaction copy contains all eight words of the supplied body header. -/
  header : ∀ j, j < 8 → readLE heap (window 0 + 8 + word (8 * j)) 8 =
    readLE m (0x2000 + word (8 * j)) 8
  /-- The witness program pointer is nil. -/
  witness : readLE heap (window 0 + 392) 8 = 0
  /-- The Taproot execution context is nil. -/
  taproot : readLE heap (window 0 + 424) 8 = 0

variable {m heap out : Memory} {flags : Script.Flags} {i : Nat}

/-- The fields covered by both targets' script-switch frame still
carry the original constructor arguments and nil pointers. -/
theorem ConstructorView.after (seen : ConstructorView m heap flags i)
    (same : RV64.Execute.LockFields (window 0) (window 1) heap out) :
    ConstructorView m out flags i := by
  have fixed := RV64.EngineWitness.KeyHash.prefixFixed
  refine ⟨(same _ _ (fixed 0 4 (by decide))).trans seen.argument,
    (same _ _ (fixed 72 8 (by decide))).trans seen.index, ?_,
    (same _ _ ?_).trans seen.witness, (same _ _ ?_).trans seen.taproot⟩
  · intro j hj
    rw [BitVec.add_assoc, same _ _ (fixed _ 8 (by interval_cases j <;> decide)),
      ← BitVec.add_assoc]
    exact seen.header j hj
  · refine ⟨.inl ⟨392, by decide, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals exact BtcLean.Impl.Btcd.RiscV.DisjointRead.atOffsets _ (by decide)
  · refine ⟨.inl ⟨424, by decide, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals exact BtcLean.Impl.Btcd.RiscV.DisjointRead.atOffsets _ (by decide)

/-- The embedded transaction points to the same complete input and
output records and scripts as the original caller's transaction. -/
theorem ConstructorView.bodyAt {body : TxBody} (seen : ConstructorView m heap flags i)
    (caller : TxFixture.BodyAt heap 0x2000 i body) (kept : TxFixture.Kept m heap) :
    TxFixture.BodyAt heap (window 0 + 8) i body := by
  apply caller.moved
  intro j hj
  apply (seen.header j hj).trans
  symm
  apply kept.read
  intro k hk
  left
  interval_cases j <;> norm_num [word] <;> omega

end BtcLean.Impl.ISA.Spend
