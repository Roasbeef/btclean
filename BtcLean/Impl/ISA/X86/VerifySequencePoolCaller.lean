import BtcLean.Impl.ISA.X86.VerifySequencePoolScripts

/-!
  # Stack and cleanup resources for the sequence caller

  The heap starts above the verifier, interpreter, TLS, stack,
  loader and input bytes. The concrete service keeps these low
  caller ranges throughout the checked path.

  Checked claims:
  * Stack copy and both allocation sites have the required frames.
  * The original template and delete symbols are present at bias zero.
  * Witness-disabled execution requires no witness-memory observation.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (UserPermit)
open Core.StackItems (Items withItems withRegion)
open Core.SequencePool
open VerifyWitness (sp low resume regs)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable [supplied : Core.CallerMemory (BitVec 64)]

variable {bytes : List UInt8} (small : bytes.length ≤ 10000)

include small

/-- The stack-copy helper can use the live 120-byte frame, read the
canary and update the main stack object without touching the canary. -/
theorem resources : Eval.Copy.Resources permissions live (memory bytes)
    (coreAMD64EvalScriptBase + 1094) sp low (sp + 1984) 0x6000 0xc0ffee where
  depth := rfl
  read := readable (by decide)
  write := writable (by decide) (by decide)
  aligned := by decide
  frame := held (by decide)
  code := ⟨held (by decide +kernel),
    separate (by decide) (by decide +kernel) (by decide +kernel),
    Segment.mappedWith (i := imageIndex coreAMD64StackCopyBase) (ordered small) rfl⟩
  alloc := ⟨held (by decide +kernel),
    separate (by decide) (by decide +kernel) (by decide +kernel),
    Segment.mappedWith (i := imageIndex coreAMD64OperatorNewBase) (ordered small) rfl⟩
  exec := executable (by decide) (by decide +kernel)
  entry := executable (by decide) (by decide +kernel)
  key := ⟨held (by decide), readable (by decide), (caller small).1,
    separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  output := ⟨held (by decide), readable (by decide), writable (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩

/-- All caller ranges used after the allocations remain live.
All Script flags are off. The non-null witness pointer is unused,
so these execution conditions hold for any selected witness. -/
theorem suffix (witness : List (List UInt8)) :
    Verify.Suffix permissions live live (memory bytes) 0 sp low 0x6000 registers
      .none witness where
  subset := fun _ h => h
  text := by
    refine ⟨?_, executable (by decide) (by decide +kernel),
      separate (by decide) (by decide +kernel) (by decide +kernel)⟩
    rw [Verify.verdictCode_eq]
    exact region_mapped (verifier small) 0 2080
  image := held (by decide +kernel)
  p2sh := ⟨⟨Segment.mappedWith (i := imageIndex coreAMD64IsPayToScriptHashBase) (ordered small) rfl,
    executable (by decide) (by decide +kernel),
    separate (by decide) (by decide +kernel) (by decide +kernel)⟩,
    held (by decide +kernel)⟩
  program := ⟨⟨Segment.mappedWith (i := imageIndex coreAMD64IsWitnessProgramBase)
    (ordered small) rfl,
    executable (by decide) (by decide +kernel),
    separate (by decide) (by decide +kernel) (by decide +kernel)⟩,
    held (by decide +kernel)⟩
  release := ⟨Segment.mappedWith (i := imageIndex coreAMD64SizedDeleteBase) (ordered small) rfl,
    executable (by decide) (by decide +kernel),
    held (by decide +kernel)⟩
  frame := held (by decide)
  active := held (by decide)
  key := ⟨held (by decide), separate (by decide) (by decide) (by decide)⟩
  status := fun _ => held (by decide)
  script := ⟨held (by decide), separate (by decide) (by decide) (by decide)⟩
  omitted := fun h => False.elim ((by decide : registers 2 ≠ 0) h)
  vector := fun h => False.elim (Bool.false_ne_true h)
  flag := rfl
  bit := rfl
  valid := fun h => False.elim (Bool.false_ne_true h)
  off := rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool
