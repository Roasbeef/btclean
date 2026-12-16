import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureScripts

/-!
  # Insertion and library calls for the RV64 locking script

  Every multi-byte push can reach the same resolved memmove
  slot. The same stack frames and constants serve all depths.

  Checked claims:
  * The caller supplies the required stack and helper images.
  * Both the one-slot copy and later growth have their constants.
  * The library stub and its resolved target lie outside all spills.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequenceFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond fills atDelete)
open Tokenizer (word)

set_option maxRecDepth 16384

variable {bytes : List UInt8} (small : bytes.length ≤ 10000)

include small

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The first insertion uses a private 112-byte frame and initializes
the main stack with data from the reader header at offset 312. -/
theorem insertion : StackCopy.Inputs permissions live (memory bytes)
    (Eval.Copy.arguments coreRV64EvalScriptBase (child sp) (sp + 56))
    coreRV64StackCopyBase (child sp + -112) 0x6028 0xc0ffee :=
  ⟨⟨kept (by decide +kernel), away (by decide +kernel),
      Segment.mappedWith (i := imageIndex coreRV64StackCopyBase) (ordered small) rfl⟩,
    ⟨kept (by decide +kernel), away (by decide +kernel),
      Segment.mappedWith (i := imageIndex coreRV64OperatorNewBase) (ordered small) rfl⟩,
    executable .copy (by decide +kernel), executable .allocate (by decide +kernel),
    rfl, by decide, by decide,
    kept (by decide), readable (by decide), writable (by decide) (by decide),
    ⟨access (by decide), cell small, away (by decide)⟩,
    ⟨Segment.mappedWith (i := imageIndex coreRV64InverseThreeBase) (ordered small) rfl,
      access (by decide), away (by decide +kernel)⟩,
    ⟨Segment.mappedWith (i := imageIndex coreRV64VectorMaxBase) (ordered small) rfl,
      access (by decide), away (by decide +kernel)⟩,
    ⟨kept (by decide), readable (by decide), writable (by decide) (by decide),
      by decide, away (by decide)⟩, rfl,
    ⟨kept (by decide), readable (by decide), by decide, away (by decide), away (by decide)⟩,
    ⟨kept (by decide), access (by decide), canary small, away (by decide), away (by decide)⟩⟩

/-- The stack, interpreter frame, status word and helper images remain
available across the first allocation and through the final releases. -/
theorem copy : Zero permissions live live (memory bytes) 0 sp 0x6028 0xc0ffee regs := by
  have suffix := suffix small []
  exact ⟨suffix.subset, suffix.verifier, suffix.release, suffix.frame, suffix.key.1,
    ⟨kept (by decide +kernel), kept (by decide), away (by decide), away (by decide),
      away (by decide), fun _ => ⟨kept (by decide), away (by decide)⟩⟩,
    insertion small, outside (by decide +kernel), outside (by decide +kernel),
    outside (by decide +kernel), outside (by decide +kernel), kept (by decide),
    kept (by decide +kernel)⟩

/-- Stack growth has the mapped eight-byte reciprocal used to test
for overflow during publication of the new array. -/
theorem tables : PairTables permissions live (memory bytes) 0 sp (regs 15) :=
  ⟨⟨kept (by decide +kernel), away (by decide +kernel),
      Segment.mappedWith (i := imageIndex coreRV64VectorOverflowBase) (ordered small) rfl⟩,
    access (by decide), outside (by decide +kernel)⟩

/-- A payload longer than one byte may use the linked memmove stub.
Its target is the same for every such call. -/
theorem library (n : Nat) :
    PairLibrary permissions live 0 0x5300 sp (regs 15) (memory bytes) n := by
  intro _
  obtain ⟨mapped, ex, clear, keep⟩ :=
    text small .memmove (imageIndex coreRV64MemmovePLTBase) rfl (by decide +kernel)
  exact ⟨⟨mapped, ex, access (by decide),
    Segment.readFieldWith (i := imageIndex coreRV64MemmoveSlot) (ordered small) rfl,
    by decide⟩, keep, clear, kept (by decide), outside (by decide), away (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySequenceFixture
