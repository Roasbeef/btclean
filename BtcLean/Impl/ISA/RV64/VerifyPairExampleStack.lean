import BtcLean.Impl.ISA.RV64.VerifyPairExampleScripts

/-!
  # RV64 insertion frames for the two-push fixture

  The verifier passes the empty stack to the interpreter. Its first
  copy requires the reciprocal and maximum vector size. The second
  insertion also reads the truncated reciprocal.

  Checked claims:
  * Both allocation sites use the mapped operator new entry.
  * The helper frames, vector headers and constants are separate.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)

set_option maxRecDepth 16384

/-- The first insertion uses a private 112-byte frame and initializes
the main stack with data from the reader header at offset 312. -/
theorem insertion : StackCopy.Inputs permissions live memory
    (Eval.Copy.arguments coreRV64EvalScriptBase (child sp) (sp + 56))
    coreRV64StackCopyBase (child sp + -112) 0x6028 0xc0ffee :=
  ⟨⟨kept (by decide +kernel), away (by decide +kernel), Segment.mapped (i := 8) ordered rfl⟩,
    ⟨kept (by decide +kernel), away (by decide +kernel), Segment.mapped (i := 18) ordered rfl⟩,
    executable (by decide +kernel), executable (by decide +kernel), rfl, by decide, by decide,
    kept (by decide), readable (by decide), writable (by decide) (by decide),
    ⟨access (by decide), cell, away (by decide)⟩,
    ⟨Segment.mapped (i := 19) ordered rfl, access (by decide), away (by decide +kernel)⟩,
    ⟨Segment.mapped (i := 21) ordered rfl, access (by decide), away (by decide +kernel)⟩,
    ⟨kept (by decide), readable (by decide), writable (by decide) (by decide),
      by decide, away (by decide)⟩, rfl,
    ⟨kept (by decide), readable (by decide), by decide, away (by decide), away (by decide)⟩,
    ⟨kept (by decide), access (by decide), canary, away (by decide), away (by decide)⟩⟩

/-- The stack, interpreter frame, status word and helper images remain
available across the first allocation and through the final releases. -/
theorem copy : Zero permissions live live memory 0 sp 0x6028 0xc0ffee regs :=
  ⟨suffix.subset, suffix.verifier, suffix.release, suffix.frame, suffix.key.1,
    ⟨kept (by decide +kernel), kept (by decide), away (by decide), away (by decide),
      away (by decide), fun _ => ⟨kept (by decide), away (by decide)⟩⟩,
    insertion, outside (by decide +kernel), outside (by decide +kernel),
    outside (by decide +kernel), outside (by decide +kernel), kept (by decide),
    kept (by decide +kernel)⟩

/-- Stack growth has the mapped eight-byte reciprocal used to test
for overflow during publication of the new array. -/
theorem tables : PairTables permissions live memory 0 sp (regs 15) :=
  ⟨⟨kept (by decide +kernel), away (by decide +kernel), Segment.mapped (i := 20) ordered rfl⟩,
    access (by decide), outside (by decide +kernel)⟩

/-- Neither one-byte payload causes a call to the external copy routine. -/
theorem noBulk (response : State → Option State) :
    PushLibrary permissions live response 0 0x5300 sp (regs 15) memory 1 ∧
      PairLibrary permissions live 0 0x5300 sp (regs 15) memory 1 :=
  ⟨fun h => False.elim (by omega), fun h => False.elim (by omega)⟩

end BtcLean.Impl.ISA.RV64.VerifyPairExample
