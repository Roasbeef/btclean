import BtcLean.Impl.ISA.X86.VerifyPairExampleScripts

/-!
  # Stack and verifier resources for two x86-64 pushes

  The helper sees the caller's reader and the stack to which it
  appends. The verifier keeps the same return word, TLS canary
  and status slot across both pushes.

  Checked claims:
  * Stack copy, the template checks and sized delete use the images
    mapped alongside the input.
  * The caller supplies the selected input's empty witness and
    disables all flags.
-/

namespace BtcLean.Impl.ISA.X86.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low regs)
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 65536

/-- The stack-copy helper can use the live 120-byte frame, read the
canary and update the main stack object without touching the canary. -/
theorem resources : Eval.Copy.Resources permissions live memory (coreAMD64EvalScriptBase + 1094)
    sp low (sp + 1984) 0x6000 0xc0ffee where
  depth := rfl
  read := readable (by decide)
  write := writable (by decide) (by decide)
  aligned := by decide
  frame := held (by decide) (by decide)
  code := ⟨held (by decide +kernel) (by decide +kernel),
    separate (by decide) (by decide +kernel) (by decide +kernel),
    Segment.mapped (i := 7) ordered rfl⟩
  alloc := ⟨held (by decide +kernel) (by decide +kernel),
    separate (by decide) (by decide +kernel) (by decide +kernel),
    Segment.mapped (i := 16) ordered rfl⟩
  exec := executable (by decide) (by decide +kernel)
  entry := executable (by decide) (by decide +kernel)
  key := ⟨held (by decide) (by decide), readable (by decide), canary,
    separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  output := ⟨held (by decide) (by decide), readable (by decide), writable (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩

/-- All caller ranges used after the allocations remain live.
The caller supplies no witness and enables no policy flags. -/
theorem suffix : Verify.Suffix permissions live live memory 0 sp low 0x6000 regs
    PositiveExample.flags (PositiveExample.tx.inputWitness PositiveExample.index) where
  subset := fun _ h => h
  text := by
    refine ⟨?_, executable (by decide) (by decide +kernel),
      separate (by decide) (by decide +kernel) (by decide +kernel)⟩
    rw [Verify.verdictCode_eq]
    exact region_mapped verifier 0 2080
  image := held (by decide +kernel) (by decide +kernel)
  p2sh := ⟨⟨Segment.mapped (i := 12) ordered rfl, executable (by decide) (by decide +kernel),
    separate (by decide) (by decide +kernel) (by decide +kernel)⟩,
    held (by decide +kernel) (by decide +kernel)⟩
  program := ⟨⟨Segment.mapped (i := 14) ordered rfl, executable (by decide) (by decide +kernel),
    separate (by decide) (by decide +kernel) (by decide +kernel)⟩,
    held (by decide +kernel) (by decide +kernel)⟩
  release := ⟨Segment.mapped (i := 15) ordered rfl, executable (by decide) (by decide +kernel),
    held (by decide +kernel) (by decide +kernel)⟩
  frame := held (by decide) (by decide)
  active := held (by decide) (by decide)
  key := ⟨held (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  status := fun _ => held (by decide) (by decide)
  script := ⟨held (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  omitted := fun _ => PositiveExample.emptyWitness
  vector := fun h => False.elim (Bool.false_ne_true h)
  flag := rfl
  bit := rfl
  valid := fun h => False.elim (Bool.false_ne_true h)
  off := rfl

end BtcLean.Impl.ISA.X86.VerifyPairExample
