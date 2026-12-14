import BtcLean.Impl.ISA.RV64.VerifyWitnessScripts

/-!
  # RV64 ScriptNum and vector insertion for OP_1

  EvalScript uses two helper frames below its own. Both calls
  reach the same pinned operator new. The dispatch table, size
  constants, vectors and canary survive the preceding writes.

  Checked claims:
  * The serializer can write its result to the temporary vector.
  * Vector insertion can read the temporary, clear its header and
    replace the main stack header.
  * The live, mapped and writable ranges supply the verifier's
    numeric entry predicate for OP_1.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.EngineWitness (interval separate)
open BtcLean.Impl.ISA.RV64.Verify
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 16384

open Eval.Numeric (arguments serializerLive Stable LiveExit)

private theorem serialSpan {a : Word} {n : Nat}
    (ok : a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ 0x5500 ∨ 0x6000 ≤ a.toNat)) :
    Span (serializerLive live low) a n :=
  (kept ok).mono fun _ h => .inl h

/-- The serializer receives its private frame, canary, mapped symbols
and the temporary header at offset 360 in the interpreter. -/
theorem serializer : Number.Inputs permissions (serializerLive live low) memory
    (arguments (put regs 2 (child sp)) (coreRV64EvalScriptBase + 1318 + 114)
      (child sp + 360) 1) coreRV64ScriptNumBase low 0x6028 0xc0ffee :=
  ⟨⟨serialSpan (by decide +kernel), away (by decide +kernel),
      Segment.mapped (i := 10) ordered rfl⟩,
    ⟨serialSpan (by decide +kernel), away (by decide +kernel),
      Segment.mapped (i := 18) ordered rfl⟩,
    executable (by decide +kernel), executable (by decide +kernel), rfl, by decide, by decide,
    serialSpan (by decide), readable (by decide), writable (by decide) (by decide),
    ⟨access (by decide), cell, away (by decide)⟩,
    ⟨serialSpan (by decide), access (by decide), canary, away (by decide), away (by decide)⟩,
    ⟨serialSpan (by decide), writable (by decide) (by decide), by decide,
      away (by decide), away (by decide +kernel)⟩⟩

/-- The insertion helper can read and update both headers without
overwriting its private frame, the size constants or the canary. -/
theorem insertion : StackMove.Inputs permissions live memory
    (arguments (put regs 2 (child sp)) (coreRV64EvalScriptBase + 1318 + 122)
      (sp + 56) (child sp + 360)) coreRV64StackMoveBase (low + 32) 0x6028 0xc0ffee :=
  ⟨⟨kept (by decide +kernel), away (by decide +kernel), Segment.mapped (i := 9) ordered rfl⟩,
    ⟨kept (by decide +kernel), away (by decide +kernel), Segment.mapped (i := 18) ordered rfl⟩,
    executable (by decide +kernel), executable (by decide +kernel), rfl, by decide, by decide,
    kept (by decide), readable (by decide), writable (by decide) (by decide),
    ⟨access (by decide), cell, away (by decide)⟩,
    ⟨Segment.mapped (i := 19) ordered rfl, access (by decide), away (by decide +kernel)⟩,
    ⟨Segment.mapped (i := 21) ordered rfl, access (by decide), away (by decide +kernel)⟩,
    ⟨kept (by decide), readable (by decide), writable (by decide) (by decide),
      by decide, away (by decide), away (by decide)⟩,
    ⟨kept (by decide), readable (by decide), writable (by decide) (by decide),
      by decide, away (by decide)⟩,
    ⟨kept (by decide), access (by decide), canary, away (by decide),
      away (by decide), away (by decide)⟩⟩

private theorem stableRegion {a : Word} {n : Nat} (ok : a.toNat + n ≤ 2 ^ 64 ∧
    0x6000 ≤ a.toNat ∧ (a.toNat + n ≤ 0x7000 ∨ 0x7800 ≤ a.toNat)) :
    Eval.Numeric.Outside live low (child sp + 360) a n := by
  have bottom : low.toNat = 0x75d0 := by decide
  have slot : (child sp + 360).toNat = 0x77c8 := by decide
  exact ⟨kept (by omega), away (by omega), away (by omega)⟩

/-- The serializer's private frame and output miss every range required
by the subsequent insertion call. -/
theorem stable :
    Stable live (coreRV64EvalScriptBase + 1318) low (child sp + 360) (sp + 56) 0x6028 :=
  ⟨stableRegion (by decide +kernel), stableRegion (by decide +kernel),
    stableRegion (by decide +kernel), stableRegion (by decide), stableRegion (by decide),
    stableRegion (by decide +kernel), stableRegion (by decide +kernel), stableRegion (by decide)⟩

/-- The active interpreter frame and the caller's status remain live,
and updating the main stack misses all of the specified read ranges. -/
theorem reserved :
    LiveExit live coreRV64EvalScriptBase (child sp) (sp + 56) (regs 15) :=
  ⟨kept (by decide +kernel), kept (by decide), away (by decide), away (by decide),
    away (by decide), fun _ => ⟨kept (by decide), away (by decide)⟩⟩

/-- The caller supplies the complete dispatch, serializer and insertion
requirements for the small integer one. -/
theorem numeric :
    Numeric permissions live memory coreRV64EvalScriptBase sp low 0x6028 0xc0ffee regs 1 :=
  ⟨reserved, Segment.mapped (i := 22) ordered rfl, outside (by decide +kernel),
    away (by decide +kernel), access (by decide), serializer, stable, insertion,
    outside (by decide +kernel), outside (by decide +kernel), outside (by decide +kernel),
    outside (by decide +kernel), outside (by decide +kernel)⟩

end BtcLean.Impl.ISA.RV64.VerifyWitness
