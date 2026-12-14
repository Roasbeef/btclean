import BtcLean.Impl.ISA.X86.VerifyPairExampleStack
import BtcLean.Impl.ISA.X86.VerifyPairExampleReleases

/-!
  # Supplying every x86-64 entry condition for two pushes

  The first byte is zero. The second is one, encoded with
  PUSHDATA1. The reader can reuse its one-byte allocation, but the
  second stack push must grow the array.

  Checked claims:
  * The runtime answers all reached calls without a memmove.
  * The caller and runtime satisfy the x86-64 entry of the
    four-machine agreement theorem.
-/

namespace BtcLean.Impl.ISA.X86.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low regs)
open Eval.Payload (withBuffer withStack appending)
open StackCopy (withHeader DataAllocation)
open Tokenizer (word)
open VerifyWitness (resume)
open Eval.Numeric (ViaNew)
open BtcLean.Impl.ISA.Spend
open Verify (PairEntry PairRun PairPushed ThroughPair Returned)

set_option maxRecDepth 65536

/-- The direct push stores the false byte first. -/
def first : Script.Token := ⟨1, [0]⟩

/-- The one-byte PUSHDATA1 stores the true byte second. -/
def second : Script.Token := ⟨76, [1]⟩

/-- The two reader calls consume the complete locking script. -/
theorem decoded :
    Script.Token.read 1 [0, 76, 1, 1] = some (first, [76, 1, 1]) ∧
    Script.Token.read 76 [1, 1] = some (second, []) := by decide +kernel

/-- The runtime supplies the five allocations and five releases for
every reached call at the given verifier entry. -/
theorem resourcesHeap : Verify.PairRuntime permissions live live respond 0 0x5300 sp low 0x6000
    0xc0ffee (regs 6) (regs 6 + 5) regs .unknown memory 5 first second [76, 1, 1] := by
  intro s _ _
  constructor
  · refine ⟨runtime s, allocations s, ?_, ?_, ?_, releaseReader s _ _ _⟩
    · intro larger
      exact False.elim ((by decide +kernel :
        ¬first.data.length < (Core.Output.payload [76, 1, 1]).length) larger)
    · intro buf fresh ptr dest t u path _ _ _
      obtain ⟨rfl, rfl, rfl⟩ := beforeGrowth path
      exact growth u
    · intro buf fresh ptr dest t u path _ _ _ array addr v _ _ _ _ _
      obtain ⟨rfl, _, _⟩ := beforeGrowth path
      exact releaseOld _ v
  intro ptr dest block addr t start run _ _
  obtain ⟨_, _, _, _, _, _, path, _⟩ := run.1
  obtain ⟨rfl, _, rfl, rfl⟩ := afterGrowth path
  exact releases start

/-- The five-byte example meets the x86-64 machine entry conditions
with no remaining runtime hypotheses. -/
theorem entry : PairEntry permissions live live respond memory regs .unknown
    0 sp low 0x6000 0x5000 0x5300 Spend.PushExample.bytes [76, 1, 1] first second
    PositiveExample.flags (PositiveExample.tx.inputWitness PositiveExample.index) :=
  ⟨0xc0ffee, regs 6, regs 6 + 5, context, ready, rfl, incoming, rfl, rfl, empty, locking,
    held (by decide) (by decide), separate (by decide) (by decide) (by decide),
    readable (by decide), held (by decide +kernel) (by decide +kernel), resources,
    held (by decide +kernel) (by decide +kernel), suffix, fun h => False.elim
      ((by decide : ¬1 < first.data.length) h), resourcesHeap⟩

end BtcLean.Impl.ISA.X86.VerifyPairExample
